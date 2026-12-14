import P.M27650
import P.M86809
import P.M26042
import P.M24064
import P.M59683
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610
open MvPolynomial E291425 IntermediateField
noncomputable section

def v372819 (q : ValuationSubring w687479 → Prop) : Prop := ∃ m : ℕ, 0 < m ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ m →
  ∀ V : ValuationSubring w687479, V.valuation (p : w687479) < 1 → q V
def w600930 {σ : Type} (V : ValuationSubring w687479) (P : MvPolynomial σ w687479) : Prop := ∀ m, P.coeff m ∈ V
theorem w656615 (V : ValuationSubring w687479) (p n : ℕ) (hp : p.Prime)
    (w573381 : V.valuation (p : w687479) < 1) (hn : ¬ p ∣ n) : V.valuation (n : w687479) = 1 := by
  have hc : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).2 hn
  have h1 : ((p : ℤ) * Nat.gcdA p n + n * Nat.gcdB p n) = 1 := by
    rw [← Nat.gcd_eq_gcd_ab, hc]; simp
  have hle : ∀ z : ℤ, V.valuation (z : w687479) ≤ 1 := fun z =>
    (V.valuation_le_one_iff _).2 (intCast_mem V z)
  have hn1 : V.valuation (n : w687479) ≤ 1 := by exact_mod_cast hle n
  by_contra w713276
  have hlt : V.valuation (n : w687479) < 1 := lt_of_le_of_ne hn1 w713276
  have h2 : (1 : w687479) = p * (Nat.gcdA p n : w687479) + n * (Nat.gcdB p n : w687479) := by
    exact_mod_cast h1.symm
  have key : V.valuation ((p : w687479) * (Nat.gcdA p n : w687479) + n * (Nat.gcdB p n : w687479)) < 1 := by
    apply lt_of_le_of_lt (Valuation.map_add _ _ _)
    apply max_lt
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) w573381
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle _)) hlt
  rw [← h2, map_one] at key
  exact lt_irrefl _ key

theorem w949789 (V : ValuationSubring w687479) (p l : ℕ) (hp : p.Prime) (hl : l.Prime)
    (w573381 : V.valuation (p : w687479) < 1) (w013595 : V.valuation (l : w687479) < 1) : l = p := by
  by_contra h
  have hnd : ¬ p ∣ l := fun hd => h ((Nat.prime_dvd_prime_iff_eq hp hl).1 hd).symm
  have := w656615 V p l hp w573381 hnd
  rw [this] at w013595
  exact lt_irrefl _ w013595

theorem w504385 (c : w687479) : ∃ d : ℕ, 0 < d ∧ ∀ (V : ValuationSubring w687479) (p : ℕ),
    p.Prime → ¬ p ∣ d → V.valuation (p : w687479) < 1 → c ∈ V := by
  obtain ⟨y, hy0, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ w687479).mpr
    (Algebra.IsAlgebraic.isAlgebraic c)).exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, fun V p hp hpd w573381 => ?_⟩
  have hint : IsIntegral V (y • c) := hy.tower_top
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hmem : (y : w687479) * c ∈ V := by
    rw [← zsmul_eq_mul, ← hz]; exact z.2
  have hy1 : V.valuation (y : w687479) = 1 := by
    have hu := w656615 V p y.natAbs hp w573381 hpd
    rcases Int.natAbs_eq y with h | h
    · rw [h, Int.cast_natCast]; exact hu
    · rw [h, Int.cast_neg, Int.cast_natCast, Valuation.map_neg]; exact hu
  have := (V.valuation_le_one_iff _).2 hmem
  rw [map_mul, hy1, one_mul] at this
  exact (V.valuation_le_one_iff _).1 this
theorem v372819.v873474 {q q'} (h : v372819 q) (h' : v372819 q') : v372819 fun V => q V ∧ q' V := by
  obtain ⟨m, hm0, hm⟩ := h
  obtain ⟨m', w960645, hm'⟩ := h'
  refine ⟨m * m', Nat.mul_pos hm0 w960645, fun p hp hd V w573381 => ⟨?_, ?_⟩⟩
  · exact hm p hp (fun h => hd (dvd_mul_of_dvd_left h _)) V w573381
  · exact hm' p hp (fun h => hd (dvd_mul_of_dvd_right h _)) V w573381
theorem v372819.all {ι : Type} [Finite ι] {q : ι → _} (h : ∀ i, v372819 (q i)) : v372819 fun V => ∀ i, q i V := by
  cases nonempty_fintype ι
  choose m hm0 hm using h
  refine ⟨∏ i, m i, Finset.prod_pos (fun i _ => hm0 i), fun p hp hd V w573381 i => ?_⟩
  exact hm i p hp (fun h => hd (h.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))) V w573381
theorem v372819.w554971 {σ : Type} (P : MvPolynomial σ w687479) : v372819 fun V => w600930 V P := by
  choose d w579870 hd using w504385
  refine ⟨∏ m ∈ P.support, d (P.coeff m), Finset.prod_pos (fun m _ => w579870 _), fun p hp hpd V w573381 m => ?_⟩
  by_cases hm : m ∈ P.support
  · exact hd _ V p hp (fun h => hpd (h.trans (Finset.dvd_prod_of_mem _ hm))) w573381
  · rw [MvPolynomial.notMem_support_iff.1 hm]; exact V.zero_mem
theorem v372819.w641148 (N : ℕ) : v372819 fun V => ∀ p : ℕ, p.Prime → (p : w771037 V) = 0 → N < p := by
  refine ⟨N.factorial, Nat.factorial_pos N, fun p hp hd V w573381 l hl w308160 => ?_⟩
  have h1 : IsLocalRing.residue V (l : V) = 0 := by rw [map_natCast]; exact w308160
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h1
  have h2 : V.valuation (l : w687479) < 1 := by simpa using h1
  rw [w949789 V p l hp hl w573381 h2]
  exact not_le.1 (fun h => hd ((hp.dvd_factorial).2 h))
theorem w580268 (V : ValuationSubring w687479) (x : w687479) (hx : x ≠ 0) (h : V.valuation x < 1) :
    V ≠ ⊤ := by
  rintro rfl
  have h1 : (⊤ : ValuationSubring w687479).valuation x⁻¹ ≤ 1 :=
    (ValuationSubring.valuation_le_one_iff _ _).2 trivial
  have h2 : (⊤ : ValuationSubring w687479).valuation (x * x⁻¹) = 1 := by
    rw [mul_inv_cancel₀ hx, map_one]
  rw [map_mul] at h2
  have : (⊤ : ValuationSubring w687479).valuation x * (⊤ : ValuationSubring w687479).valuation x⁻¹ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h1) h
  rw [h2] at this
  exact lt_irrefl _ this

theorem w867437 {q} (h : ¬ v372819 q) : ∃ V : ℕ → ValuationSubring w687479, (∀ i, V i ≠ ⊤ ∧ ¬ q (V i)) ∧
    ∀ q', v372819 q' → ∀ᶠ i in Filter.atTop, q' (V i) := by
  have key : ∀ i : ℕ, ∃ p : ℕ, p.Prime ∧ i < p ∧ ∃ V : ValuationSubring w687479,
      V.valuation (p : w687479) < 1 ∧ ¬ q V := by
    intro i
    have hi : ¬ ∀ p : ℕ, p.Prime → ¬ p ∣ i.factorial →
        ∀ V : ValuationSubring w687479, V.valuation (p : w687479) < 1 → q V :=
      fun H => h ⟨i.factorial, Nat.factorial_pos i, H⟩
    push Not at hi
    obtain ⟨p, hp, hpd, V, hV, hq⟩ := hi
    refine ⟨p, hp, ?_, V, hV, hq⟩
    by_contra hle
    push Not at hle
    exact hpd (Nat.dvd_factorial hp.pos hle)
  choose p hp hip V hV hq using key
  refine ⟨V, fun i => ⟨w580268 (V i) (p i)
    (Nat.cast_ne_zero.2 (hp i).ne_zero) (hV i), hq i⟩, ?_⟩
  rintro q' ⟨m, hm, H⟩
  rw [Filter.eventually_atTop]
  refine ⟨m, fun i hi => H (p i) (hp i) ?_ (V i) (hV i)⟩
  intro hd
  have := Nat.le_of_dvd hm hd
  have := hip i
  omega

section
variable {σ : Type} [Fintype σ]
theorem w382379 {σ : Type} (V : ValuationSubring w687479) (P : MvPolynomial σ w687479) (m : σ →₀ ℕ) :
    (w296764 V P).coeff m = w657514 V (P.coeff m) := by
  classical
  unfold w296764
  rw [coeff_sum, Finset.sum_eq_single m]
  · simp only [coeff_monomial, ↓reduceIte]
  · intro b _ hb
    simp only [coeff_monomial, hb, ↓reduceIte]
  · intro h
    simp only [coeff_monomial, ↓reduceIte]
    rw [notMem_support_iff.mp h]
    unfold w657514
    split_ifs with h0
    · exact map_zero (IsLocalRing.residue V)
    · rfl

theorem w724993 {σ : Type} (V : ValuationSubring w687479) (P : MvPolynomial σ w687479)
    (h : ∀ m, P.coeff m ∈ V) : ∃ P' : MvPolynomial σ V, map V.toSubring.subtype P' = P := by
  have : P ∈ Set.range (map (σ := σ) V.toSubring.subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.mp hc
    exact ⟨⟨_, h n⟩, rfl⟩
  exact this

theorem w992057 {σ : Type} (V : ValuationSubring w687479) (P' : MvPolynomial σ V) :
    w296764 V (map V.toSubring.subtype P') = map (IsLocalRing.residue V) P' := by
  ext m
  rw [w382379, coeff_map, coeff_map]
  unfold w657514
  split_ifs with h
  · rfl
  · exact absurd (P'.coeff m).2 h

theorem w185695 {σ : Type} (V : ValuationSubring w687479) (J : Ideal (MvPolynomial σ w687479)) :
    w865197 V J = Ideal.map (map (IsLocalRing.residue V)) (Ideal.comap (map (σ := σ) V.toSubring.subtype) J) := by
  apply le_antisymm
  · rw [w865197, Ideal.span_le]
    rintro _ ⟨P, ⟨w513829, hV⟩, rfl⟩
    obtain ⟨P', rfl⟩ := w724993 V P hV
    rw [w992057]
    exact Ideal.mem_map_of_mem _ w513829
  · rw [Ideal.map_le_iff_le_comap]
    intro P' hP'
    rw [Ideal.mem_comap, ← w992057]
    apply Ideal.subset_span
    refine ⟨_, ⟨hP', fun m => ?_⟩, rfl⟩
    rw [coeff_map]
    exact (P'.coeff m).2

theorem w062950 {V} {J : Ideal (MvPolynomial σ w687479)} {Q} : Q ∈ w865197 V J ↔ ∃ P ∈ J, w600930 V P ∧ w296764 V P = Q := by
  rw [w185695, Ideal.mem_map_iff_of_surjective _ (map_surjective _ IsLocalRing.residue_surjective)]
  constructor
  · rintro ⟨P', hP', rfl⟩
    refine ⟨_, hP', fun m => ?_, w992057 V P'⟩
    rw [coeff_map]
    exact (P'.coeff m).2
  · rintro ⟨P, w513829, hV, rfl⟩
    obtain ⟨P', rfl⟩ := w724993 V P hV
    exact ⟨P', w513829, (w992057 V P').symm⟩
theorem w331219 {τ : Type} (V : ValuationSubring w687479) (Q : MvPolynomial τ w687479)
    (h : ∀ m, Q.coeff m ∈ V) : ∃ w398590 : MvPolynomial τ V, map (algebraMap V w687479) w398590 = Q := by
  classical
  refine ⟨∑ m ∈ Q.support, monomial m ⟨Q.coeff m, h m⟩, ?_⟩
  rw [map_sum]
  simp only [map_monomial]
  exact Q.support_sum_monomial_coeff

theorem w531186 {τ R S : Type} [CommRing R] [CommRing S] (m : MonomialOrder τ) (f : R →+* S)
    (hf : Function.Injective f) (p : MvPolynomial τ R) : m.degree (map f p) = m.degree p := by
  classical
  simp only [MonomialOrder.degree, support_map_of_injective p hf]

theorem w727775 {τ : Type} [Finite τ] (m : MonomialOrder τ) (I : Ideal (MvPolynomial τ w687479)) :
    ∃ (D : Finset (τ →₀ ℕ)) (G : (τ →₀ ℕ) → MvPolynomial τ w687479),
      (∀ d ∈ D, G d ∈ I ∧ m.degree (G d) = d ∧ m.leadingCoeff (G d) = 1) ∧
      ∀ P ∈ I, P ≠ 0 → ∃ d ∈ D, d ≤ m.degree P := by
  classical
  let M : Set (τ →₀ ℕ) := {d | ∃ P ∈ I, P ≠ 0 ∧ m.degree P = d}
  let w373349 : Set (MvPolynomial τ w687479) := (fun s => monomial s (1 : w687479)) '' M
  have hfg : (Submodule.span (MvPolynomial τ w687479) w373349).FG := IsNoetherian.noetherian _
  obtain ⟨s', hs', w477261⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  let ch : MvPolynomial τ w687479 → (τ →₀ ℕ) := fun x => if h : x ∈ w373349 then h.choose else 0
  have hch : ∀ x ∈ w373349, ch x ∈ M ∧ monomial (ch x) (1 : w687479) = x := by
    intro x hx
    simp only [ch, hx, ↓reduceDIte]
    exact hx.choose_spec
  let pick : (τ →₀ ℕ) → MvPolynomial τ w687479 := fun d => if h : d ∈ M then h.choose else 0
  have w816570 : ∀ d ∈ M, pick d ∈ I ∧ pick d ≠ 0 ∧ m.degree (pick d) = d := by
    intro d hd
    simp only [pick, hd, ↓reduceDIte]
    exact hd.choose_spec
  refine ⟨s'.image ch, fun d => (m.leadingCoeff (pick d))⁻¹ • pick d, ?_, ?_⟩
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨h1, h2, h3⟩ := w816570 _ (hch x (hs' hx)).1
    have hl : m.leadingCoeff (pick (ch x)) ≠ 0 := m.leadingCoeff_ne_zero_iff.2 h2
    have hreg : IsRegular (m.leadingCoeff (pick (ch x)))⁻¹ := IsRegular.of_ne_zero (inv_ne_zero hl)
    have w795580 := m.degree_smul_of_isRegular hreg (f := pick (ch x))
    refine ⟨Submodule.smul_of_tower_mem _ _ h1, w795580.trans h3, ?_⟩
    rw [MonomialOrder.leadingCoeff, w795580, coeff_smul, ← MonomialOrder.leadingCoeff, smul_eq_mul,
      inv_mul_cancel₀ hl]
  · intro P hP hP0
    have hM : m.degree P ∈ M := ⟨P, hP, hP0, rfl⟩
    have hmem : monomial (m.degree P) (1 : w687479) ∈ Submodule.span (MvPolynomial τ w687479) w373349 :=
      Submodule.subset_span ⟨_, hM, rfl⟩
    rw [w477261] at hmem
    have hle : Submodule.span (MvPolynomial τ w687479) (s' : Set (MvPolynomial τ w687479)) ≤
        Ideal.span ((fun s => monomial s (1 : w687479)) '' ((s'.image ch : Finset (τ →₀ ℕ)) : Set (τ →₀ ℕ))) := by
      refine Submodule.span_le.2 fun x hx => Ideal.subset_span ?_
      refine ⟨ch x, ?_, (hch x (hs' hx)).2⟩
      simp only [Finset.coe_image]
      exact Set.mem_image_of_mem _ hx
    have h2 := mem_ideal_span_monomial_image.1 (hle hmem) (m.degree P) (by
      simp)
    obtain ⟨d, hd, w484462⟩ := h2
    exact ⟨d, by simpa using hd, w484462⟩

theorem w894391 {ι : Type} [Fintype ι] (g : ι → MvPolynomial σ w687479) : v372819 fun V => ∀ P ∈ Ideal.span (Set.range g), w600930 V P →
    ∃ c : ι → MvPolynomial σ w687479, (∀ i, w600930 V (c i)) ∧ P = ∑ i, c i * g i := by
  classical
  let _ : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  have : WellFoundedGT σ := Finite.to_wellFoundedGT
  let m : MonomialOrder σ := MonomialOrder.lex
  obtain ⟨D, G, hG, w159613⟩ := w727775 m (Ideal.span (Set.range g))
  have ha : ∀ d : D, ∃ a : ι → MvPolynomial σ w687479, ∑ i, a i * g i = G d := fun d =>
    Ideal.mem_span_range_iff_exists_fun.1 (hG d d.2).1
  choose a ha using ha
  obtain ⟨N, hN, hq⟩ := v372819.all (ι := D) (q := fun d V => w600930 V (G d) ∧ ∀ i, w600930 V (a d i))
    (fun d => v372819.v873474 (v372819.w554971 _) (v372819.all fun i => v372819.w554971 _))
  refine ⟨N, hN, fun p hp w237598 V hV => ?_⟩
  have hV' := hq p hp w237598 V hV
  intro P hP w161318
  have hf : Function.Injective (algebraMap V w687479) := FaithfulSMul.algebraMap_injective _ _
  choose w123711 w405861 using fun d : D => w331219 V (G d) (hV' d).1
  choose w691979 hav using fun (d : D) (i : ι) => w331219 V (a d i) ((hV' d).2 i)
  obtain ⟨w996845, w403388⟩ := w331219 V P w161318
  have w620941 : ∀ d : D, m.degree (w123711 d) = d := fun d => by
    rw [← w531186 m _ hf, w405861 d]; exact (hG d d.2).2.1
  have hunit : ∀ d : D, IsUnit (m.leadingCoeff (w123711 d)) := by
    intro d
    have h1 : m.leadingCoeff (w123711 d) = 1 := by
      apply hf
      rw [map_one, ← (hG d d.2).2.2, MonomialOrder.leadingCoeff, MonomialOrder.leadingCoeff, ← coeff_map,
        w405861 d, w620941 d, (hG d d.2).2.1]
    rw [h1]; exact isUnit_one
  obtain ⟨q, r, hqr, -, hr⟩ := m.div hunit w996845
  have hsum : map (algebraMap V w687479) (Finsupp.linearCombination (MvPolynomial σ V) w123711 q) =
      ∑ d : D, map (algebraMap V w687479) (q d) * G d := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [smul_eq_mul, map_mul, w405861 d]
  have w788995 : P = ∑ d : D, map (algebraMap V w687479) (q d) * G d + map (algebraMap V w687479) r := by
    rw [← w403388, hqr, map_add, hsum]
  have hr0 : map (algebraMap V w687479) r = 0 := by
    by_contra w713276
    have hI : map (algebraMap V w687479) r ∈ Ideal.span (Set.range g) := by
      have : map (algebraMap V w687479) r = P - ∑ d : D, map (algebraMap V w687479) (q d) * G d := by
        rw [w788995]; ring
      rw [this]
      refine Ideal.sub_mem _ hP (Ideal.sum_mem _ fun d _ => Ideal.mul_mem_left _ _ (hG d d.2).1)
    obtain ⟨d, hd, hle⟩ := w159613 _ hI w713276
    have w421475 : r ≠ 0 := fun h => w713276 (by rw [h, map_zero])
    rw [w531186 m _ hf] at hle
    exact hr _ (m.degree_mem_support w421475) ⟨d, hd⟩ (by rw [w620941]; exact hle)
  refine ⟨fun i => map (algebraMap V w687479) (∑ d : D, q d * w691979 d i), fun i n => ?_, ?_⟩
  · rw [coeff_map]; exact Subtype.prop _
  · rw [w788995, hr0, add_zero]
    simp only [map_sum, map_mul, hav, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← ha d, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
theorem w958379 (V : ValuationSubring w687479) (a : w687479) (h : a ∈ V) :
    w657514 V a = IsLocalRing.residue V ⟨a, h⟩ := by
  unfold w657514
  split_ifs
  rfl

theorem w128335 (V : ValuationSubring w687479) : w657514 V 0 = 0 := by
  rw [w958379 V 0 V.zero_mem]; exact map_zero (IsLocalRing.residue V)

theorem w223688 (V : ValuationSubring w687479) : w657514 V 1 = 1 := by
  rw [w958379 V 1 V.one_mem]; exact map_one (IsLocalRing.residue V)

theorem w359433 (V : ValuationSubring w687479) (x c y : w687479) (hx : x ∈ V) (hc : c ∈ V) (hy : y ∈ V)
    (h : w657514 V c = 0) : w657514 V (x - c * y) = w657514 V x := by
  have hm : x - c * y ∈ V := sub_mem hx (mul_mem hc hy)
  rw [w958379 V _ hm, w958379 V _ hx]
  rw [w958379 V _ hc] at h
  have e : (⟨x - c * y, hm⟩ : V) = ⟨x, hx⟩ - ⟨c, hc⟩ * ⟨y, hy⟩ := rfl
  rw [e, map_sub, map_mul, h, zero_mul, sub_zero]

theorem w425795 (V : ValuationSubring w687479) (P : MvPolynomial σ w687479) (μ : σ →₀ ℕ) :
    (w296764 V P).coeff μ = w657514 V (P.coeff μ) := by
  classical
  unfold w296764
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, w128335]

theorem w436968 (V : ValuationSubring w687479) (r : MvPolynomial σ w687479) (hr : r ≠ 0) :
    ∃ (c : w687479) (μ : σ →₀ ℕ), w600930 V (c • r) ∧ (c • r).coeff μ = 1 := by
  obtain ⟨μ, hμ, hmax⟩ := Finset.exists_max_image r.support (fun ν => V.valuation (r.coeff ν))
    (support_nonempty.2 hr)
  have h0 : r.coeff μ ≠ 0 := mem_support_iff.1 hμ
  refine ⟨(r.coeff μ)⁻¹, μ, fun ν => ?_, ?_⟩
  · rw [coeff_smul, smul_eq_mul]
    by_cases hν : ν ∈ r.support
    · rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀]
      have w573381 : V.valuation (r.coeff μ) ≠ 0 := by simpa using h0
      have := hmax ν hν
      rw [inv_mul_le_iff₀ (zero_lt_iff.2 w573381), mul_one]; exact this
    · rw [notMem_support_iff.1 hν, mul_zero]; exact V.zero_mem
  · rw [coeff_smul, smul_eq_mul, inv_mul_cancel₀ h0]

theorem w603955 (V : ValuationSubring w687479) (w097175 : MonomialOrder σ) (J : Ideal (MvPolynomial σ w687479))
    (ι : Type) (g : ι → MvPolynomial σ w687479) (w564648 : ∀ i, g i ∈ J) (hg1 : ∀ i, w097175.leadingCoeff (g i) = 1)
    (hgb : ∀ f ∈ J, f ≠ 0 → ∃ i, w097175.degree (g i) ≤ w097175.degree f) (hgV : ∀ i, w600930 V (g i))
    (P : MvPolynomial σ w687479) (hPJ : P ∈ J) (w161318 : w600930 V P) (hP : w296764 V P ≠ 0) :
    ∃ P' ∈ J, w600930 V P' ∧ w296764 V P' = w296764 V P ∧ w657514 V (w097175.leadingCoeff P') ≠ 0 := by
  classical
  suffices H : ∀ s : w097175.syn, ∀ P0 : MvPolynomial σ w687479, w097175.toSyn (w097175.degree P0) = s → P0 ∈ J → w600930 V P0 →
      w296764 V P0 = w296764 V P → ∃ P' ∈ J, w600930 V P' ∧ w296764 V P' = w296764 V P ∧ w657514 V (w097175.leadingCoeff P') ≠ 0 from
    H _ P rfl hPJ w161318 rfl
  intro s
  induction s using WellFoundedLT.induction with
  | _ s ih =>
  intro P0 hs w237791 w560043 w352914
  by_cases hlc : w657514 V (w097175.leadingCoeff P0) = 0
  · have w395377 : P0 ≠ 0 := by
      rintro rfl
      apply hP
      rw [← w352914]
      simp [w296764]
    obtain ⟨i, hi⟩ := hgb P0 w237791 w395377
    obtain ⟨c, hc⟩ : ∃ c, c = w097175.leadingCoeff P0 := ⟨_, rfl⟩
    rw [← hc] at hlc
    obtain ⟨d, hd⟩ : ∃ d, d = w097175.degree P0 - w097175.degree (g i) := ⟨_, rfl⟩
    obtain ⟨w047994, hP1⟩ : ∃ w047994, w047994 = P0 - monomial d c * g i := ⟨_, rfl⟩
    have w093242 : c ∈ V := hc ▸ w560043 _
    have w734129 : ∀ μ, w047994.coeff μ = P0.coeff μ - c * (if d ≤ μ then (g i).coeff (μ - d) else 0) := by
      intro μ
      rw [hP1, coeff_sub, coeff_monomial_mul']
      split_ifs <;> simp
    have w530306 : w600930 V w047994 := by
      intro μ
      rw [w734129]
      refine sub_mem (w560043 μ) (mul_mem w093242 ?_)
      split_ifs
      · exact hgV i _
      · exact V.zero_mem
    have w426568 : w296764 V w047994 = w296764 V P := by
      rw [← w352914]
      ext μ
      rw [w425795, w425795, w734129]
      refine w359433 V _ _ _ (w560043 μ) w093242 ?_ hlc
      split_ifs
      · exact hgV i _
      · exact V.zero_mem
    have w687796 : w047994 ∈ J := hP1 ▸ J.sub_mem w237791 (J.mul_mem_left _ (w564648 i))
    have w272506 : w047994 ≠ 0 := by
      intro h0
      apply hP
      rw [← w426568, h0]
      simp [w296764]
    have htop : w047994.coeff (w097175.degree P0) = 0 := by
      rw [w734129, hd, if_pos (tsub_le_self), tsub_tsub_cancel_of_le hi]
      have : (g i).coeff (w097175.degree (g i)) = 1 := hg1 i
      rw [this, mul_one, hc, MonomialOrder.leadingCoeff, sub_self]
    have hle : w097175.toSyn (w097175.degree w047994) ≤ w097175.toSyn (w097175.degree P0) := by
      rw [hP1]
      apply le_trans MonomialOrder.degree_sub_le
      simp only [sup_le_iff, le_refl, true_and]
      apply le_trans MonomialOrder.degree_mul_le
      have h1 : w097175.toSyn (w097175.degree (monomial d c)) ≤ w097175.toSyn d := MonomialOrder.degree_monomial_le c
      calc w097175.toSyn (w097175.degree (monomial d c) + w097175.degree (g i))
          = w097175.toSyn (w097175.degree (monomial d c)) + w097175.toSyn (w097175.degree (g i)) := map_add _ _ _
        _ ≤ w097175.toSyn d + w097175.toSyn (w097175.degree (g i)) := add_le_add h1 le_rfl
        _ = w097175.toSyn (w097175.degree P0) := by rw [← map_add, hd, tsub_add_cancel_of_le hi]
    have hlt : w097175.toSyn (w097175.degree w047994) < s := by
      rw [← hs]
      refine lt_of_le_of_ne hle fun e => ?_
      have e' : w097175.degree w047994 = w097175.degree P0 := w097175.toSyn.injective e
      exact (w097175.coeff_degree_ne_zero_iff.2 w272506) (e' ▸ htop)
    exact ih _ hlt w047994 rfl w687796 w530306 w426568
  · exact ⟨P0, w237791, w560043, w352914, hlc⟩

theorem w543970 (w097175 : MonomialOrder σ) (J : Ideal (MvPolynomial σ w687479)) :
    ∃ (ι : Type) (_ : Finite ι) (g : ι → MvPolynomial σ w687479), (∀ i, g i ∈ J) ∧
      (∀ i, w097175.leadingCoeff (g i) = 1) ∧ ∀ f ∈ J, f ≠ 0 → ∃ i, w097175.degree (g i) ≤ w097175.degree f := by
  classical
  let S : Set (σ →₀ ℕ) := {μ | ∃ f ∈ J, f ≠ 0 ∧ w097175.degree f = μ}
  let M : Set (σ →₀ ℕ) := {μ | Minimal (· ∈ S) μ}
  have hM : M.Finite := WellQuasiOrderedLE.finite_of_isAntichain (setOfPred_minimal_antichain _)
  have hch : ∀ μ : M, ∃ f ∈ J, f ≠ 0 ∧ w097175.degree f = μ.1 := fun μ => μ.2.prop
  choose f w411111 w029106 hfd using hch
  have hreg : ∀ μ : M, IsRegular (w097175.leadingCoeff (f μ))⁻¹ := fun μ =>
    IsRegular.of_ne_zero (inv_ne_zero (w097175.leadingCoeff_ne_zero_iff.2 (w029106 μ)))
  refine ⟨M, hM.to_subtype, fun μ => (w097175.leadingCoeff (f μ))⁻¹ • f μ, fun μ => ?_, fun μ => ?_, ?_⟩
  · exact Submodule.smul_of_tower_mem J _ (w411111 μ)
  · rw [MonomialOrder.leadingCoeff, MonomialOrder.degree_smul_of_isRegular (hreg μ), coeff_smul, smul_eq_mul]
    exact inv_mul_cancel₀ (w097175.leadingCoeff_ne_zero_iff.2 (w029106 μ))
  · intro F w733848 hF0
    have hS : w097175.degree F ∈ S := ⟨F, w733848, hF0, rfl⟩
    obtain ⟨b, hb, w986866⟩ := (Set.isPWO_of_wellQuasiOrderedLE S).exists_le_minimal hS
    refine ⟨⟨b, w986866⟩, ?_⟩
    simp only
    rw [MonomialOrder.degree_smul_of_isRegular (hreg _), hfd]
    exact hb

theorem w795018 (V : ValuationSubring w687479) (w097175 : MonomialOrder σ) (J : Ideal (MvPolynomial σ w687479))
    (ι : Type) (g : ι → MvPolynomial σ w687479) (w564648 : ∀ i, g i ∈ J) (hg1 : ∀ i, w097175.leadingCoeff (g i) = 1)
    (hgb : ∀ f ∈ J, f ≠ 0 → ∃ i, w097175.degree (g i) ≤ w097175.degree f) (hgV : ∀ i, w600930 V (g i))
    (a : MvPolynomial σ w687479) (ha : a ∉ J) :
    ∃ (c : w687479) (P : MvPolynomial σ w687479), w600930 V P ∧ c • a - P ∈ J ∧ w296764 V P ∉ w865197 V J := by
  classical
  obtain ⟨q, r, w157548, -, hr⟩ := MonomialOrder.div (m := w097175) (b := g)
    (fun i => by rw [hg1 i]; exact isUnit_one) a
  have w745081 : Finsupp.linearCombination (MvPolynomial σ w687479) g q ∈ J := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact J.sum_mem fun i _ => J.smul_mem _ (w564648 i)
  have w870350 : a - r ∈ J := by
    have : a - r = Finsupp.linearCombination (MvPolynomial σ w687479) g q := by
      rw [w157548]; ring
    rw [this]; exact w745081
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply ha
    simpa using w870350
  obtain ⟨c, μ, w093242, hc1⟩ := w436968 V r hr0
  refine ⟨c, c • r, w093242, ?_, ?_⟩
  · rw [← smul_sub]
    exact Submodule.smul_of_tower_mem J c w870350
  · intro hmem
    have w713276 : w296764 V (c • r) ≠ 0 := by
      intro h
      have := congrArg (fun Q : MvPolynomial σ (w771037 V) => Q.coeff μ) h
      rw [w425795, hc1, w223688] at this
      exact one_ne_zero (this.trans (by simp))
    obtain ⟨P0, w237791, w560043, w556994⟩ := w062950.1 hmem
    obtain ⟨P', w342535, w313367, w976730, hlc⟩ :=
      w603955 V w097175 J ι g w564648 hg1 hgb hgV P0 w237791 w560043 (by rw [w556994]; exact w713276)
    have w928189 : P' ≠ 0 := by
      rintro rfl
      apply hlc
      rw [MonomialOrder.leadingCoeff_zero, w128335]
    obtain ⟨i, hi⟩ := hgb P' w342535 w928189
    have h1 : (w296764 V (c • r)).coeff (w097175.degree P') ≠ 0 := by
      rw [← w556994, ← w976730, w425795]
      exact hlc
    rw [w425795] at h1
    have h2 : (c • r).coeff (w097175.degree P') ≠ 0 := by
      intro h
      rw [h, w128335] at h1
      exact h1 rfl
    rw [coeff_smul, smul_eq_mul] at h2
    exact hr _ (mem_support_iff.2 (right_ne_zero_of_mul h2)) i hi

theorem w263590 (J : Ideal (MvPolynomial σ w687479)) : v372819 fun V => ∀ a ∉ J, ∃ (c : w687479) (P : MvPolynomial σ w687479), w600930 V P ∧ c • a - P ∈ J ∧
    w296764 V P ∉ w865197 V J := by
  classical
  let _ : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  obtain ⟨ι, hι, g, w564648, hg1, hgb⟩ := w543970 (MonomialOrder.lex (σ := σ)) J
  obtain ⟨m, hm, w261986⟩ := v372819.all (q := fun i V => w600930 V (g i)) fun i => v372819.w554971 (g i)
  exact ⟨m, hm, fun p hp w527694 V hV a ha =>
    w795018 V _ J ι g w564648 hg1 hgb (w261986 p hp w527694 V hV) a ha⟩
theorem w665578 (V : ValuationSubring w687479) (P : MvPolynomial σ w687479) (m : σ →₀ ℕ) :
    (w296764 V P).coeff m = w657514 V (P.coeff m) := by
  classical
  unfold w296764
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    simp only [w657514, V.zero_mem, ↓reduceDIte]
    exact (map_zero (IsLocalRing.residue V)).symm
theorem w541272 (V : ValuationSubring w687479) {x y : w687479} (hx : x ∈ V) (hy : y ∈ V)
    (h : w657514 V x = w657514 V y) : V.valuation (x - y) < 1 := by
  simp only [w657514, hx, hy, ↓reduceDIte] at h
  have h' := sub_eq_zero.mpr h
  rw [← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h'
  simpa using h'
theorem w815927 (V : ValuationSubring w687479) (c : MvPolynomial σ w687479) (hc : w600930 V c) (z : σ → w687479)
    (hz : ∀ i, z i ∈ V) : MvPolynomial.eval z c ∈ V := by
  rw [MvPolynomial.eval_eq]
  exact sum_mem fun d _ => mul_mem (hc d) (prod_mem fun i _ => pow_mem (hz i) _)
theorem w751732 (J : Ideal (MvPolynomial σ w687479)) (a : MvPolynomial σ w687479) (ha : a ∉ J) :
    ∃ z : σ → w687479, ∀ u, u * a ∈ J → MvPolynomial.eval z u = 0 := by
  have hL : J.colon {a} ≠ ⊤ := by
    intro htop
    apply ha
    have h1 : (1 : MvPolynomial σ w687479) ∈ J.colon {a} := htop ▸ Submodule.mem_top
    simpa using Submodule.mem_colon_singleton.mp h1
  obtain ⟨M, hM, w944725⟩ := Ideal.exists_le_maximal _ hL
  obtain ⟨z, hz⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mp hM
  refine ⟨z, fun u hu => ?_⟩
  have hu' : u ∈ M := w944725 (Submodule.mem_colon_singleton.mpr (by simpa [smul_eq_mul] using hu))
  rw [hz, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hu'
  simpa [MvPolynomial.coe_aeval_eq_eval] using hu'
theorem w135795 {J : Ideal (MvPolynomial σ w687479)} {a} (h : a ∉ J) : v372819 fun V => w600930 V a ∧ w296764 V a ∉ w865197 V J := by
  classical
  obtain ⟨z, hz⟩ := w751732 J a h
  obtain ⟨s, hs⟩ : J.FG := IsNoetherian.noetherian J
  let g : Option s → MvPolynomial σ w687479 := fun o => Option.elim o a (fun x => x.1)
  have w605446 : J ≤ Ideal.span (Set.range g) := by
    rw [← hs]
    exact Ideal.span_mono fun x hx => ⟨some ⟨x, hx⟩, rfl⟩
  obtain ⟨m, hm, H⟩ := v372819.v873474 (v372819.w554971 a)
    (v372819.v873474 (w894391 g) (w547292 fun i : σ => (MvPolynomial.C (z i) : MvPolynomial σ w687479)))
  refine ⟨m, hm, fun p hp w527694 V hV => ?_⟩
  obtain ⟨ha, hf, hzV⟩ := H p hp w527694 V hV
  have w068154 : ∀ i, z i ∈ V := fun i => by simpa using hzV i 0
  refine ⟨ha, fun hmem => ?_⟩
  obtain ⟨Q, w686241, hQ, hQa⟩ := w062950.mp hmem
  have w268641 : ∀ m', V.valuation ((a - Q).coeff m') < 1 := by
    intro m'
    have h1 := congrArg (fun R => R.coeff m') hQa
    simp only [w665578] at h1
    have h2 := w541272 V (ha m') (hQ m') h1.symm
    simpa [MvPolynomial.coeff_sub] using h2
  have w055743 : a - Q ≠ 0 := by
    intro h0
    apply h
    rw [sub_eq_zero.mp h0]
    exact w686241
  obtain ⟨m0, hm0, hmax⟩ := (a - Q).support.exists_max_image (fun m' => V.valuation ((a - Q).coeff m'))
    (MvPolynomial.support_nonempty.mpr w055743)
  have w452736 : (a - Q).coeff m0 ≠ 0 := MvPolynomial.mem_support_iff.mp hm0
  have he : w600930 V (MvPolynomial.C ((a - Q).coeff m0)⁻¹ * (a - Q)) := by
    intro m'
    rw [MvPolynomial.coeff_C_mul]
    by_cases hm' : m' ∈ (a - Q).support
    · rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀]
      have w573381 : 0 < V.valuation ((a - Q).coeff m0) := (Valuation.pos_iff _).mpr w452736
      rw [inv_mul_le_one₀ w573381]
      exact hmax m' hm'
    · rw [MvPolynomial.notMem_support_iff.mp hm', mul_zero]
      exact V.zero_mem
  have w965850 : MvPolynomial.C ((a - Q).coeff m0)⁻¹ * (a - Q) ∈ Ideal.span (Set.range g) :=
    Ideal.mul_mem_left _ _ (sub_mem (Ideal.subset_span ⟨none, rfl⟩) (w605446 w686241))
  obtain ⟨c, hc, hce⟩ := hf _ w965850 he
  have hu : (1 - MvPolynomial.C ((a - Q).coeff m0) * c none) * a ∈ J := by
    have hbe : a - Q = MvPolynomial.C ((a - Q).coeff m0) * (MvPolynomial.C ((a - Q).coeff m0)⁻¹ * (a - Q)) := by
      rw [← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ w452736, MvPolynomial.C_1, one_mul]
    rw [hce, Fintype.sum_option] at hbe
    have w729057 : a - Q = MvPolynomial.C ((a - Q).coeff m0) * (c none * a + ∑ x : s, c (some x) * x.1) := hbe
    have w759487 : (1 - MvPolynomial.C ((a - Q).coeff m0) * c none) * a
        = Q + MvPolynomial.C ((a - Q).coeff m0) * ∑ x : s, c (some x) * x.1 := by
      linear_combination w729057
    rw [w759487]
    refine J.add_mem w686241 (J.mul_mem_left _ (J.sum_mem fun x _ => J.mul_mem_left _ ?_))
    rw [← hs]
    exact Ideal.subset_span x.2
  have h0 := hz _ hu
  simp only [map_sub, map_one, map_mul, MvPolynomial.eval_C] at h0
  have hcz := w815927 V (c none) (hc none) z w068154
  have hlt : V.valuation ((a - Q).coeff m0 * MvPolynomial.eval z (c none)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((ValuationSubring.valuation_le_one_iff V _).mpr hcz)) (w268641 m0)
  rw [← sub_eq_zero.mp h0] at hlt
  simp at hlt
theorem w901599 (V : ValuationSubring w687479) (Q : MvPolynomial σ V) :
    w296764 V (map V.subtype Q) = map (IsLocalRing.residue V) Q := by
  classical
  ext m
  rw [coeff_map]
  unfold w296764
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rw [coeff_map]
    simp [w657514, (Q.coeff m).2]
  · rw [MvPolynomial.notMem_support_iff, coeff_map] at h
    have h0 : Q.coeff m = 0 := by
      apply Subtype.ext
      simpa using h
    rw [h0, map_zero]

theorem w079913 (V : ValuationSubring w687479) (P : MvPolynomial σ w687479) (hP : w600930 V P) :
    ∃ Q : MvPolynomial σ V, map V.subtype Q = P := by
  refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, hP m⟩, ?_⟩
  rw [map_sum]
  simp only [map_monomial]
  exact (MvPolynomial.as_sum P).symm

theorem w881402 (J : Ideal (MvPolynomial σ w687479)) (f) :
    v372819 fun V => w865197 V (J ⊔ Ideal.span {f}) = w865197 V J ⊔ Ideal.span {w296764 V f} := by
  classical
  obtain ⟨s, hs⟩ : J.FG := IsNoetherian.noetherian J
  let g : Option s → MvPolynomial σ w687479 := fun o => Option.elim o f (fun i => (i : MvPolynomial σ w687479))
  have w340300 : ∀ i : s, (i : MvPolynomial σ w687479) ∈ J := fun i => by
    rw [← hs]
    exact Ideal.subset_span i.2
  have w477261 : Ideal.span (Set.range g) = J ⊔ Ideal.span {f} := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)
      | some i => exact Ideal.mem_sup_left (w340300 i)
    · apply sup_le
      · rw [← hs]
        apply Ideal.span_le.mpr
        intro x hx
        exact Ideal.subset_span ⟨some ⟨x, hx⟩, rfl⟩
      · rw [Ideal.span_singleton_le_iff_mem]
        exact Ideal.subset_span ⟨none, rfl⟩
  obtain ⟨m, hm, w264725⟩ := (w894391 g).v873474 (v372819.w554971 f)
  refine ⟨m, hm, fun p hp w527694 V hV => ?_⟩
  obtain ⟨hfl, hf⟩ := w264725 p hp w527694 V hV
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨P, ⟨hPJ, w161318⟩, rfl⟩
    rw [← w477261] at hPJ
    obtain ⟨c, w093242, hPc⟩ := hfl P hPJ w161318
    obtain ⟨P', hP'⟩ := w079913 V P w161318
    obtain ⟨c', hc'⟩ := w079913 V (c none) (w093242 none)
    obtain ⟨f', hf'⟩ := w079913 V f hf
    have hA : P - c none * f ∈ J := by
      have : P - c none * f = ∑ i : s, c (some i) * (i : MvPolynomial σ w687479) := by
        rw [hPc, Fintype.sum_option]
        simp [g]
      rw [this]
      exact J.sum_mem fun i _ => J.mul_mem_left _ (w340300 i)
    have w030833 : map V.subtype (P' - c' * f') = P - c none * f := by
      rw [map_sub, map_mul, hP', hc', hf']
    have w922893 : w600930 V (P - c none * f) := fun n => by
      rw [← w030833, coeff_map]
      exact ((P' - c' * f').coeff n).2
    have hR : w296764 V P = w296764 V (P - c none * f) + map (IsLocalRing.residue V) c' * w296764 V f := by
      rw [← w030833, ← hf', w901599, w901599, ← hP', w901599, map_sub, map_mul]
      ring
    rw [hR]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span ⟨_, ⟨hA, w922893⟩, rfl⟩))
      (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
  · apply sup_le
    · apply Ideal.span_mono
      rintro _ ⟨P, ⟨h1, h2⟩, rfl⟩
      exact ⟨P, ⟨Ideal.mem_sup_left h1, h2⟩, rfl⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨f, ⟨Ideal.mem_sup_right (Ideal.mem_span_singleton_self f), hf⟩, rfl⟩
theorem w673769 {τ : Type} (V : ValuationSubring w687479) (P : MvPolynomial τ w687479) (m : τ →₀ ℕ) :
    (w296764 V P).coeff m = w657514 V (P.coeff m) := by
  classical
  unfold w296764
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.mp hm]
    unfold w657514
    rw [dif_pos V.zero_mem]
    show IsLocalRing.residue V 0 = 0
    exact map_zero _

theorem w904859 {τ : Type} (V : ValuationSubring w687479) (x : MvPolynomial τ V) :
    w296764 V (MvPolynomial.map (algebraMap V w687479) x) = MvPolynomial.map (IsLocalRing.residue V) x := by
  ext m
  rw [w673769, coeff_map, coeff_map]
  unfold w657514
  rw [dif_pos (show (algebraMap V w687479) (x.coeff m) ∈ V from (x.coeff m).2)]
  rfl

theorem w908776 {τ : Type} (V : ValuationSubring w687479) (P : MvPolynomial τ w687479) (h : w600930 V P) :
    ∃ x : MvPolynomial τ V, MvPolynomial.map (algebraMap V w687479) x = P := by
  classical
  refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, h m⟩, ?_⟩
  rw [map_sum]
  simp only [map_monomial]
  exact (as_sum P).symm

theorem w551804 {τ : Type} (V : ValuationSubring w687479) (x : MvPolynomial τ V) :
    w600930 V (MvPolynomial.map (algebraMap V w687479) x) := fun m => by
  rw [coeff_map]
  exact (x.coeff m).2

theorem w818367 {τ : Type} (V : ValuationSubring w687479) (x : MvPolynomial τ V)
    (hx : MvPolynomial.map (IsLocalRing.residue V) x = 0) :
    ∃ w ∈ IsLocalRing.maximalIdeal V, ∃ b : MvPolynomial τ V, x = C w * b := by
  have hc : ∀ m, x.coeff m ∈ IsLocalRing.maximalIdeal V := fun m => by
    have := congrArg (fun y : MvPolynomial τ (w771037 V) => y.coeff m) hx
    have h1 : IsLocalRing.residue V (x.coeff m) = 0 := by
      rw [coeff_map] at this
      exact this
    exact (IsLocalRing.residue_eq_zero_iff _).mp h1
  let I : Ideal V := Ideal.span ((fun m => x.coeff m) '' (x.support : Set (τ →₀ ℕ)))
  have hI : I.IsPrincipal := IsBezout.isPrincipal_of_FG I (Submodule.fg_span (Set.Finite.image _ x.support.finite_toSet))
  let w := Submodule.IsPrincipal.generator I
  have w852892 : I = Ideal.span {w} := (Ideal.span_singleton_generator I).symm
  have hle : I ≤ IsLocalRing.maximalIdeal V := by
    refine Ideal.span_le.mpr ?_
    intro y hy
    obtain ⟨m, -, rfl⟩ := hy
    exact hc m
  refine ⟨w, hle (Submodule.IsPrincipal.generator_mem I), ?_⟩
  have hdvd : C w ∣ x := by
    rw [C_dvd_iff_dvd_coeff]
    intro m
    by_cases hm : x.coeff m = 0
    · rw [hm]; exact dvd_zero w
    · have hmem : x.coeff m ∈ I := Ideal.subset_span (Set.mem_image_of_mem _ (mem_support_iff.mpr hm))
      rw [w852892] at hmem
      exact Ideal.mem_span_singleton.mp hmem
  obtain ⟨b, hb⟩ := hdvd
  exact ⟨b, hb⟩

theorem w810326 {J : Ideal (MvPolynomial σ w687479)} {g} (h : ∀ a, g * a ∈ J → a ∈ J) :
    v372819 fun V => ∀ a, w296764 V g * a ∈ w865197 V J → a ∈ w865197 V J := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian J : J.FG)
  have w340300 : ∀ x ∈ s, x ∈ J := fun x hx => hs ▸ Submodule.subset_span hx
  let G : Option s → MvPolynomial σ w687479 := fun o => Option.elim o g Subtype.val
  have w815212 : J ≤ Ideal.span (Set.range G) := by
    rw [← hs]
    refine Submodule.span_le.mpr ?_
    intro x hx
    exact Ideal.subset_span ⟨some ⟨x, hx⟩, rfl⟩
  have w053551 : Ideal.span {g} ≤ Ideal.span (Set.range G) :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span ⟨none, rfl⟩))
  obtain ⟨m, hm, hP⟩ := v372819.v873474 (w894391 G) (v372819.w554971 g)
  refine ⟨m, hm, fun p hp w527694 V hV => ?_⟩
  obtain ⟨w947021, hg⟩ := hP p hp w527694 V hV
  intro Q hQ
  obtain ⟨g', hg'⟩ := w908776 V g hg
  obtain ⟨q', rfl⟩ := MvPolynomial.map_surjective _ (IsLocalRing.residue_surjective (R := V)) Q
  have w728137 : w296764 V g * MvPolynomial.map (IsLocalRing.residue V) q' =
      w296764 V (g * MvPolynomial.map (algebraMap V w687479) q') := by
    rw [← hg', ← map_mul, w904859, w904859, map_mul]
  rw [w728137, w062950] at hQ
  obtain ⟨P, hPJ, w161318, w788995⟩ := hQ
  obtain ⟨p', hp'⟩ := w908776 V P w161318
  have hd : MvPolynomial.map (IsLocalRing.residue V) (g' * q' - p') = 0 := by
    rw [← hg', ← hp', ← map_mul, w904859, w904859] at w788995
    rw [map_sub, w788995, sub_self]
  obtain ⟨w, hw, b', hb'⟩ := w818367 V _ hd
  have key : g * MvPolynomial.map (algebraMap V w687479) q' - P =
      C (algebraMap V w687479 w) * MvPolynomial.map (algebraMap V w687479) b' := by
    rw [← hg', ← hp', ← map_mul, ← map_sub, hb', map_mul, map_C]
  have hres : IsLocalRing.residue V w = 0 := (IsLocalRing.residue_eq_zero_iff w).mpr hw
  by_cases h0 : algebraMap V w687479 w = 0
  · rw [h0, C_0, zero_mul, sub_eq_zero] at key
    have ha : MvPolynomial.map (algebraMap V w687479) q' ∈ J := h _ (by rw [key]; exact hPJ)
    exact w062950.mpr ⟨_, ha, w551804 V q', w904859 V q'⟩
  · have hu : IsUnit (C (algebraMap V w687479 w) : MvPolynomial σ w687479) := (Ne.isUnit h0).map C
    have hb1 : C (algebraMap V w687479 w) * MvPolynomial.map (algebraMap V w687479) b' ∈ J ⊔ Ideal.span {g} := by
      rw [← key]
      exact sub_mem (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self g)))
        (Ideal.mem_sup_left hPJ)
    have hb2 : MvPolynomial.map (algebraMap V w687479) b' ∈ Ideal.span (Set.range G) :=
      sup_le w815212 w053551 ((Ideal.unit_mul_mem_iff_mem _ hu).mp hb1)
    obtain ⟨c, w093242, hc⟩ := w947021 _ hb2 (w551804 V b')
    rw [Fintype.sum_option] at hc
    obtain ⟨c0, hc0⟩ := w908776 V (c none) (w093242 none)
    have w220781 : ∑ i : s, c (some i) * G (some i) ∈ J :=
      Ideal.sum_mem _ (fun i _ => J.mul_mem_left _ (w340300 i.1 i.2))
    have w736210 : G none = g := rfl
    rw [w736210] at hc
    have hmem : MvPolynomial.map (algebraMap V w687479) q' - C (algebraMap V w687479 w) * c none ∈ J := by
      refine h _ ?_
      have e : g * (MvPolynomial.map (algebraMap V w687479) q' - C (algebraMap V w687479 w) * c none) =
          P + C (algebraMap V w687479 w) * ∑ i : s, c (some i) * G (some i) := by
        linear_combination key + C (algebraMap V w687479 w) * hc
      rw [e]
      exact add_mem hPJ (J.mul_mem_left _ w220781)
    have e2 : MvPolynomial.map (algebraMap V w687479) q' - C (algebraMap V w687479 w) * c none =
        MvPolynomial.map (algebraMap V w687479) (q' - C w * c0) := by
      rw [map_sub, map_mul, map_C, hc0]
    refine w062950.mpr ⟨_, hmem, ?_, ?_⟩
    · rw [e2]; exact w551804 V _
    · rw [e2, w904859, map_sub, map_mul, map_C, hres, C_0, zero_mul, sub_zero]
theorem w162409 (V : ValuationSubring w687479) (a : V) : w657514 V (a : w687479) = IsLocalRing.residue V a := by
  simp [w657514, a.2]

theorem w104935 {ι : Type} (V : ValuationSubring w687479) (P : MvPolynomial ι w687479)
    (hP : ∀ m, P.coeff m ∈ V) :
    ∃ Q : MvPolynomial ι V, map V.subtype Q = P ∧ map (IsLocalRing.residue V) Q = w296764 V P := by
  refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, hP m⟩, ?_, ?_⟩
  · rw [map_sum]
    simp only [map_monomial]
    exact (MvPolynomial.as_sum P).symm
  · rw [map_sum]
    simp only [map_monomial]
    unfold w296764
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← w162409 V ⟨P.coeff m, hP m⟩]

theorem w358928 {τ R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (S T : Finset (τ →₀ ℕ))
    (f : MvPolynomial τ R) :
    map (map φ) ((∑ m : S, monomial (m : τ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) R)) *
      (∑ m : T, monomial (m : τ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) R)) - map C f) =
    (∑ m : S, monomial (m : τ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) R')) *
      (∑ m : T, monomial (m : τ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) R')) - map C (map φ f) := by
  simp only [map_sub, map_mul, map_sum, map_monomial, map_X, MvPolynomial.map_map, map_comp_C]

theorem w768710 {τ R : Type} [CommRing R] (S T : Finset (τ →₀ ℕ)) (f : MvPolynomial τ R)
    (z : S ⊕ T → R) :
    map (eval z) ((∑ m : S, monomial (m : τ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) R)) *
      (∑ m : T, monomial (m : τ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) R)) - map C f) =
    (∑ m : S, monomial (m : τ →₀ ℕ) (z (Sum.inl m))) * (∑ m : T, monomial (m : τ →₀ ℕ) (z (Sum.inr m))) - f := by
  have h : (eval z).comp C = RingHom.id R := RingHom.ext fun r => eval_C r
  simp only [map_sub, map_mul, map_sum, map_monomial, eval_X, MvPolynomial.map_map, h, MvPolynomial.map_id]

theorem w623025 {τ K : Type} [Field K] {g h f : MvPolynomial τ K} (hgh : g * h = f) (hf : f ≠ 0)
    {a d : ℕ} (hd : f.totalDegree = d) (ha : 1 ≤ a) (w437290 : a < d) (hg : g.totalDegree ≤ a)
    (hh : h.totalDegree ≤ d - a) : ¬ IsUnit g ∧ ¬ IsUnit h := by
  have hg0 : g ≠ 0 := by rintro rfl; exact hf (by rw [← hgh, zero_mul])
  have w767044 : h ≠ 0 := by rintro rfl; exact hf (by rw [← hgh, mul_zero])
  have hs := totalDegree_mul_of_isDomain hg0 w767044
  rw [hgh, hd] at hs
  refine ⟨fun hu => ?_, fun hu => ?_⟩
  · have := (isUnit_iff_totalDegree_of_isReduced.1 hu).2
    omega
  · have := (isUnit_iff_totalDegree_of_isReduced.1 hu).2
    omega

theorem w629136 {τ K : Type} [Field K] {g : MvPolynomial τ K} (h0 : g ≠ 0) (hu : ¬ IsUnit g) :
    1 ≤ g.totalDegree := by
  by_contra hlt
  have hz : g.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at hz
  apply hu
  rw [hz]
  exact (isUnit_iff_ne_zero.2 fun hc => h0 (by rw [hz, hc, C_0])).map C

theorem w829053 {τ R : Type} [CommSemiring R] (S : Finset (τ →₀ ℕ)) (g : MvPolynomial τ R)
    (hS : g.support ⊆ S) : ∑ m : S, monomial (m : τ →₀ ℕ) (g.coeff m) = g := by
  rw [Finset.sum_coe_sort S (fun m => monomial m (g.coeff m))]
  conv_rhs => rw [g.as_sum]
  symm
  refine Finset.sum_subset hS fun m _ hm => ?_
  rw [notMem_support_iff.1 hm, monomial_zero]

theorem w346966 {τ R : Type} [CommSemiring R] (a : ℕ) (S : Finset (τ →₀ ℕ))
    (hS : ∀ m ∈ S, m.degree ≤ a) (c : S → R) :
    (∑ m : S, monomial (m : τ →₀ ℕ) (c m)).totalDegree ≤ a := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => (totalDegree_monomial_le _ _).trans ?_)
  exact hS m.1 m.2

theorem w398297 {τ R : Type} [CommSemiring R] (g : MvPolynomial τ R) (m : τ →₀ ℕ)
    (hm : m ∈ g.support) : m.degree ≤ g.totalDegree :=
  le_totalDegree hm

theorem w900459 {τ : Type} [Finite τ] (J : Ideal (MvPolynomial τ w687479))
    (h : ∀ x : τ → w687479, ∃ p ∈ J, eval x p ≠ 0) : (1 : MvPolynomial τ w687479) ∈ J := by
  have h1 : (1 : MvPolynomial τ w687479) ∈ vanishingIdeal w687479 (zeroLocus w687479 J) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    obtain ⟨p, hp, w713276⟩ := h x
    exact absurd (by simpa using hx p hp) w713276
  rw [vanishingIdeal_zeroLocus_eq_radical] at h1
  obtain ⟨n, hn⟩ := h1
  simpa using hn

theorem w207693 (χ : MvPolynomial σ w687479) (hχ : Irreducible χ) (a : ℕ) :
    v372819 fun V => 1 ≤ a → a < χ.totalDegree → ∀ g h : MvPolynomial σ (w771037 V), g.totalDegree ≤ a →
      h.totalDegree ≤ χ.totalDegree - a → g * h ≠ w296764 V χ := by
  by_cases hA : 1 ≤ a ∧ a < χ.totalDegree
  swap
  · exact ⟨1, one_pos, fun _ _ _ _ _ h1 h2 => absurd ⟨h1, h2⟩ hA⟩
  obtain ⟨w350689, w158765⟩ := hA
  set S : Finset (σ →₀ ℕ) := (Finsupp.finite_of_degree_le (σ := σ) a).toFinset with hS
  set T : Finset (σ →₀ ℕ) := (Finsupp.finite_of_degree_le (σ := σ) (χ.totalDegree - a)).toFinset with hT
  have hSd : ∀ m ∈ S, m.degree ≤ a := fun m hm => by simpa [hS] using hm
  have w416322 : ∀ m ∈ T, m.degree ≤ χ.totalDegree - a := fun m hm => by simpa [hT] using hm
  set E : MvPolynomial σ (MvPolynomial (S ⊕ T) w687479) :=
    (∑ m : S, monomial (m : σ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) w687479)) *
      (∑ m : T, monomial (m : σ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) w687479)) - map C χ with hE
  have h1 : (1 : MvPolynomial (S ⊕ T) w687479) ∈ Ideal.span (Set.range fun m : E.support => E.coeff m) := by
    apply w900459
    intro x
    by_contra w713276
    simp only [not_exists, not_and, not_not] at w713276
    have h0 : map (eval x) E = 0 := by
      ext m
      rw [coeff_map, show (0 : MvPolynomial σ w687479).coeff m = 0 by simp]
      by_cases hm : m ∈ E.support
      · exact w713276 (E.coeff m) (Ideal.subset_span ⟨⟨m, hm⟩, rfl⟩)
      · rw [notMem_support_iff.1 hm, map_zero]
    rw [hE, w768710] at h0
    have hgh := sub_eq_zero.1 h0
    have w247376 := w623025 hgh hχ.ne_zero rfl w350689 w158765 (w346966 a S hSd _)
      (w346966 _ T w416322 _)
    rcases hχ.isUnit_or_isUnit hgh.symm with hu | hu
    · exact w247376.1 hu
    · exact w247376.2 hu
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 h1
  obtain ⟨M, hM, hMp⟩ := v372819.v873474 (v372819.w554971 χ) (v372819.all (fun i : E.support => v372819.w554971 (c i)))
  refine ⟨M, hM, fun p hp w729626 V hV _ _ g h hg hh hgh => ?_⟩
  obtain ⟨w460252, w093242⟩ := hMp p hp w729626 V hV
  obtain ⟨w198577, w366450, w827054⟩ := w104935 V χ w460252
  choose w246706 hc1 w009678 using fun i => w104935 V (c i) (w093242 i)
  set w537404 : MvPolynomial σ (MvPolynomial (S ⊕ T) V) :=
    (∑ m : S, monomial (m : σ →₀ ℕ) (X (Sum.inl m) : MvPolynomial (S ⊕ T) V)) *
      (∑ m : T, monomial (m : σ →₀ ℕ) (X (Sum.inr m) : MvPolynomial (S ⊕ T) V)) - map C w198577 with w736808
  have w004449 : map (map V.subtype) w537404 = E := by
    rw [w736808, w358928, w366450]
  have w759487 : ∑ i, w246706 i * w537404.coeff i = 1 := by
    apply MvPolynomial.map_injective (f := V.subtype) Subtype.val_injective
    rw [map_sum, map_one, ← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hc1, ← coeff_map, w004449]
  set z : S ⊕ T → w771037 V := Sum.elim (fun m => g.coeff m) (fun m => h.coeff m) with hz
  have w579418 : ∀ i, eval z (map (IsLocalRing.residue V) (w537404.coeff i)) = 0 := by
    intro i
    rw [← coeff_map, ← coeff_map, w736808, w358928, w827054, w768710]
    have hg' : ∑ m : S, monomial (m : σ →₀ ℕ) (z (Sum.inl m)) = g :=
      w829053 S g fun m hm => by
        simpa [hS] using (w398297 g m hm).trans hg
    have hh' : ∑ m : T, monomial (m : σ →₀ ℕ) (z (Sum.inr m)) = h :=
      w829053 T h fun m hm => by
        simpa [hT] using (w398297 h m hm).trans hh
    rw [hg', hh', hgh, sub_self]
    simp
  have hfin := congrArg (fun P => eval z (map (IsLocalRing.residue V) P)) w759487
  simp only [map_sum, map_mul, map_one, w579418, mul_zero, Finset.sum_const_zero] at hfin
  exact zero_ne_one hfin

theorem w446126 {χ : MvPolynomial σ w687479} (h : Irreducible χ) : v372819 fun V => Irreducible (w296764 V χ) := by
  have w549795 : χ ≠ 0 := h.ne_zero
  have w110546 : 1 ≤ χ.totalDegree := w629136 w549795 h.not_isUnit
  obtain ⟨m0, hm0, w120197⟩ : ∃ m0 ∈ χ.support, m0.degree = χ.totalDegree := by
    by_contra hno
    simp only [not_exists, not_and] at hno
    have hlt : ∀ m ∈ χ.support, m.degree ≤ χ.totalDegree - 1 := fun m hm => by
      have h1 := w398297 χ m hm
      have h2 := hno m hm
      omega
    have h3 : χ.totalDegree ≤ χ.totalDegree - 1 := by
      unfold totalDegree
      exact Finset.sup_le fun m hm => hlt m hm
    omega
  obtain ⟨M, hM, hMp⟩ := v372819.v873474 (v372819.v873474 (v372819.w554971 χ) (v372819.w554971 (C (χ.coeff m0)⁻¹ : MvPolynomial σ w687479)))
    (v372819.all (fun a : Fin χ.totalDegree => w207693 χ h a))
  refine ⟨M, hM, fun p hp w729626 V hV => ?_⟩
  obtain ⟨⟨w460252, hinv⟩, w424931⟩ := hMp p hp w729626 V hV
  obtain ⟨w198577, w366450, w827054⟩ := w104935 V χ w460252
  have w107972 : ((w198577.coeff m0 : V) : w687479) = χ.coeff m0 := by rw [← w366450, coeff_map]; rfl
  have hnz : χ.coeff m0 ≠ 0 := mem_support_iff.1 hm0
  have hi : (χ.coeff m0)⁻¹ ∈ V := by simpa using hinv 0
  have hu : IsUnit (w198577.coeff m0) :=
    IsUnit.of_mul_eq_one (⟨(χ.coeff m0)⁻¹, hi⟩ : V) (Subtype.ext (by simp [w107972, hnz]))
  have hc0 : (w296764 V χ).coeff m0 ≠ 0 := by
    rw [← w827054, coeff_map]
    exact (hu.map (IsLocalRing.residue V)).ne_zero
  have w713276 : w296764 V χ ≠ 0 := fun h0 => hc0 (by rw [h0]; simp)
  have w112245 : χ.totalDegree ≤ (w296764 V χ).totalDegree := w120197 ▸ le_totalDegree (mem_support_iff.2 hc0)
  have hle : (w296764 V χ).totalDegree ≤ χ.totalDegree := by
    unfold w296764
    exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun m hm => (totalDegree_monomial_le _ _).trans (le_totalDegree hm))
  refine ⟨fun hu' => ?_, fun g k hgk => ?_⟩
  · have := (isUnit_iff_totalDegree_of_isReduced.1 hu').2
    omega
  · by_contra hcon
    rw [not_or] at hcon
    have hg0 : g ≠ 0 := by rintro rfl; exact w713276 (by rw [hgk, zero_mul])
    have w532320 : k ≠ 0 := by rintro rfl; exact w713276 (by rw [hgk, mul_zero])
    have hg1 := w629136 hg0 hcon.1
    have w578897 := w629136 w532320 hcon.2
    have hs := totalDegree_mul_of_isDomain hg0 w532320
    rw [← hgk] at hs
    exact w424931 ⟨g.totalDegree, by omega⟩ hg1 (show g.totalDegree < χ.totalDegree by omega) g k le_rfl
      (show k.totalDegree ≤ χ.totalDegree - g.totalDegree by omega) hgk.symm

variable {k : Type} [Field k] {n : ℕ}
structure w289150 (I : Ideal (MvPolynomial σ k)) (u : Fin n → MvPolynomial σ k) (θ Δ : MvPolynomial σ k) (N : ℕ) : Prop where
  out : ∃ χ : MvPolynomial (Option (Fin n)) k, Irreducible χ ∧ (optionEquivLeft k _ χ).Monic ∧ χ.degreeOf none = N ∧
    (∀ P, aeval (fun o => Option.elim o θ u) P ∈ I ↔ χ ∣ P) ∧ Δ - aeval (fun o => Option.elim o θ u) (pderiv none χ) ∈ I
  ne : Δ ∉ I
  int : ∀ i, ∃ ψ : MvPolynomial (Option (Fin n)) k, (optionEquivLeft k _ ψ).Monic ∧ aeval (fun o => Option.elim o (X i) u) ψ ∈ I
  w348245 : ∀ i, ∃ Q : MvPolynomial (Option (Fin n)) k, Δ * X i - aeval (fun o => Option.elim o θ u) Q ∈ I
variable {I : Ideal (MvPolynomial σ k)} {u : Fin n → MvPolynomial σ k} {θ Δ : MvPolynomial σ k} {N : ℕ}
theorem w552570 (hr : ∀ a, Δ * a ∈ I → a ∈ I) (d : ℕ) (a : MvPolynomial σ k)
    (ha : Δ ^ d * a ∈ I) : a ∈ I := by
  induction d generalizing a with
  | zero => simpa using ha
  | succ d ih => exact hr a (ih (Δ * a) (by rwa [pow_succ, mul_assoc] at ha))
theorem w727913 (h : w289150 I u θ Δ N) (f : MvPolynomial σ k) :
    ∃ d : ℕ, ∃ Q : MvPolynomial (Option (Fin n)) k,
      Ideal.Quotient.mk I (Δ ^ d * f) = Ideal.Quotient.mk I (aeval (fun o => Option.elim o θ u) Q) := by
  obtain ⟨χ, -, -, -, -, hD⟩ := h.out
  have hD' : Ideal.Quotient.mk I Δ =
      Ideal.Quotient.mk I (aeval (fun o => Option.elim o θ u) (pderiv none χ)) :=
    Ideal.Quotient.eq.mpr hD
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, by simp⟩
  | add p q hp hq =>
    obtain ⟨dp, P, hP⟩ := hp
    obtain ⟨dq, Q, hQ⟩ := hq
    refine ⟨dp + dq, pderiv none χ ^ dq * P + pderiv none χ ^ dp * Q, ?_⟩
    simp only [map_mul, map_pow, map_add] at hP hQ ⊢
    rw [← hD', ← hP, ← hQ]
    ring
  | mul_X p i hp =>
    obtain ⟨d, P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := h.w348245 i
    have hQ' := Ideal.Quotient.eq.mpr hQ
    refine ⟨d + 1, P * Q, ?_⟩
    simp only [map_mul, map_pow] at hP hQ' ⊢
    rw [← hP, ← hQ']
    ring
theorem w289150.v113605 (h : w289150 I u θ Δ N) (hr : ∀ a, Δ * a ∈ I → a ∈ I) : I.IsPrime := by
  obtain ⟨χ, hirr, -, -, w157548, -⟩ := h.out
  have hp : Prime χ := irreducible_iff_prime.mp hirr
  refine Ideal.isPrime_iff.mpr ⟨fun htop => h.ne (by rw [htop]; exact Submodule.mem_top), ?_⟩
  intro x y hxy
  obtain ⟨d, P, hP⟩ := w727913 h x
  obtain ⟨e, Q, hQ⟩ := w727913 h y
  have hPQ : aeval (fun o => Option.elim o θ u) (P * Q) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_mul, ← hP, ← hQ,
      ← map_mul (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    have hxy' : Δ ^ d * x * (Δ ^ e * y) = Δ ^ d * Δ ^ e * (x * y) := by ring
    rw [hxy']
    exact I.mul_mem_left _ hxy
  rcases hp.dvd_or_dvd ((w157548 _).mp hPQ) with h1 | h1
  · left
    refine w552570 hr d x ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem, hP, Ideal.Quotient.eq_zero_iff_mem]
    exact (w157548 _).mpr h1
  · right
    refine w552570 hr e y ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem, hQ, Ideal.Quotient.eq_zero_iff_mem]
    exact (w157548 _).mpr h1
theorem w336690 {A K L : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [FiniteDimensional K L] (t : L) (ht : Algebra.adjoin K {t} = ⊤)
    (w552858 : IsIntegral A t) (hsep : Polynomial.aeval t (Polynomial.derivative (minpoly A t)) ≠ 0) (c : L)
    (hc : IsIntegral A c) : Polynomial.aeval t (Polynomial.derivative (minpoly A t)) * c ∈ Algebra.adjoin A {t} := by
  have hK : minpoly K t = (minpoly A t).map (algebraMap A K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K w552858
  have hd : Polynomial.aeval t (Polynomial.derivative (minpoly K t)) = Polynomial.aeval t (Polynomial.derivative (minpoly A t)) := by
    rw [hK, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
  have w216465 : IsIntegral K t := w552858.tower_top
  have w771277 : IsSeparable K t := by
    rw [IsSeparable, Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible w216465)]
    intro h0
    apply hsep
    rw [← hd, h0, map_zero]
  have htop : IntermediateField.adjoin K {t} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin K {t} := by rw [ht]; exact Algebra.mem_top
    exact IntermediateField.algebra_adjoin_le_adjoin K {t} hx
  have h1 : Algebra.IsSeparable K (IntermediateField.adjoin K {t}) :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K L).2 w771277
  have : Algebra.IsSeparable K L :=
    Algebra.IsSeparable.of_algHom K (IntermediateField.adjoin K {t})
      (((IntermediateField.equivOfEq htop).symm.toAlgHom).comp
        (IntermediateField.topEquiv (F := K) (E := L)).symm.toAlgHom)
  have hmem : c ∈ (Algebra.traceForm K L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin A {t})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    have hai : IsIntegral A a := adjoin_le_integralClosure w552858 ha
    rw [Algebra.traceForm_apply]
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1
      (Algebra.isIntegral_trace (L := K) (hc.mul hai))
    exact Submodule.mem_one.2 ⟨r, hr⟩
  rw [traceForm_dualSubmodule_adjoin A K ht w552858, Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨b, hb, hbc⟩ := hmem
  have w713276 : Polynomial.aeval t (Polynomial.derivative (minpoly K t)) ≠ 0 := hd ▸ hsep
  rw [← hd, ← hbc, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ w713276, one_mul]
  exact hb

theorem w241309 {ι R : Type} [CommRing R] (P : MvPolynomial (Option ι) R) :
    MvPolynomial.optionEquivLeft R ι (MvPolynomial.pderiv none P) =
      Polynomial.derivative (MvPolynomial.optionEquivLeft R ι P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.derivative_add]
  | mul_X p i hp =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul,
      Polynomial.derivative_mul, hp]
    cases i with
    | none =>
      simp [MvPolynomial.optionEquivLeft_X_none, MvPolynomial.pderiv_X_self]
      ring
    | some j =>
      simp [MvPolynomial.optionEquivLeft_X_some, MvPolynomial.pderiv_X_of_ne]
      ring

theorem w558367 {ι k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (x : ι → Ω)
    (hx : AlgebraicIndependent k x) (s : Ω) (P : MvPolynomial (Option ι) k) :
    Polynomial.aeval s (hx.mvPolynomialOptionEquivPolynomialAdjoin P) =
      MvPolynomial.aeval (fun o => Option.elim o s x) P := by
  have : ((Polynomial.aeval s : Polynomial (Algebra.adjoin k (Set.range x)) →ₐ[_] Ω).restrictScalars k).comp
      hx.mvPolynomialOptionEquivPolynomialAdjoin.toAlgHom =
      MvPolynomial.aeval (fun o => Option.elim o s x) := by
    apply MvPolynomial.algHom_ext
    intro o
    cases o with
    | none => simp [AlgebraicIndependent.mvPolynomialOptionEquivPolynomialAdjoin_X_none]
    | some i =>
      simp [AlgebraicIndependent.mvPolynomialOptionEquivPolynomialAdjoin_X_some,
        hx.algebraMap_aevalEquiv]
  exact DFunLike.congr_fun this P

theorem w462702 {A K Ω : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Field K] [Field Ω] [Algebra A K] [IsFractionRing A K] [Algebra K Ω] [Algebra A Ω]
    [IsScalarTower A K Ω] (t : Ω) (w552858 : IsIntegral A t)
    (hsep : Polynomial.aeval t (Polynomial.derivative (minpoly A t)) ≠ 0) (c : Ω)
    (w982931 : c ∈ IntermediateField.adjoin K {t}) (hc : IsIntegral A c) :
    Polynomial.aeval t (Polynomial.derivative (minpoly A t)) * c ∈ Algebra.adjoin A {t} := by
  have w216465 : IsIntegral K t := w552858.tower_top
  have : FiniteDimensional K (IntermediateField.adjoin K {t}) :=
    IntermediateField.adjoin.finiteDimensional w216465
  have : IsScalarTower A (IntermediateField.adjoin K {t}) Ω :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let f : IntermediateField.adjoin K {t} →ₐ[A] Ω :=
    IsScalarTower.toAlgHom A (IntermediateField.adjoin K {t}) Ω
  have hf : Function.Injective f := fun a b h => (algebraMap (IntermediateField.adjoin K {t}) Ω).injective h
  let tg : IntermediateField.adjoin K {t} := IntermediateField.AdjoinSimple.gen K t
  have w863348 : f tg = t := rfl
  have w159613 : minpoly A tg = minpoly A t :=
    (minpoly.algebraMap_eq (algebraMap (IntermediateField.adjoin K {t}) Ω).injective tg).symm
  have w679187 : IsIntegral A tg := (isIntegral_algHom_iff f hf).1 w552858
  have htop : Algebra.adjoin K {tg} = ⊤ := by
    have := (IntermediateField.adjoin.powerBasis w216465).adjoin_gen_eq_top
    rwa [IntermediateField.adjoin.powerBasis_gen] at this
  have hc' : IsIntegral A (⟨c, w982931⟩ : IntermediateField.adjoin K {t}) :=
    (isIntegral_algHom_iff f hf).1 hc
  have w974988 : Polynomial.aeval tg (Polynomial.derivative (minpoly A tg)) ≠ 0 := by
    rw [w159613]
    intro h0
    apply hsep
    have h1 := congrArg f h0
    rw [← Polynomial.aeval_algHom_apply, w863348, map_zero] at h1
    exact h1
  have key := w336690 tg htop w679187 w974988 ⟨c, w982931⟩ hc'
  have w362322 : f (Polynomial.aeval tg (Polynomial.derivative (minpoly A tg)) * ⟨c, w982931⟩) ∈
      (Algebra.adjoin A {tg}).map f := Subalgebra.mem_map.2 ⟨_, key, rfl⟩
  rw [AlgHom.map_adjoin_singleton, map_mul, ← Polynomial.aeval_algHom_apply, w863348, w159613] at w362322
  exact w362322

theorem w396100 {ι τ Ω : Type} [Field Ω] [Algebra k Ω] (y : τ → Ω)
    (θ : MvPolynomial τ k) (u : ι → MvPolynomial τ k) (P : MvPolynomial (Option ι) k) :
    aeval y (aeval (fun o => Option.elim o θ u) P) =
      aeval (fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a))) P := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have hf : (fun o : Option ι => aeval y (Option.elim o θ u)) =
      fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a)) := by
    funext o
    cases o <;> rfl
  rw [hf]

theorem w294061 {ι : Type} (P : MvPolynomial ι k) :
    optionEquivLeft k ι (rename some P) = Polynomial.C P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, MvPolynomial.optionEquivLeft_X_some]

open IntermediateField.algebraAdjoinAdjoin in
theorem w981492 (h : w289150 I u θ Δ N) {Ω : Type} [Field Ω] [Algebra k Ω]
    {y : σ → Ω} (hy : w001567 k y = I) (t : Ω) (ht : aeval y θ = t) (ub : Fin n → Ω)
    (w108786 : ∀ a, aeval y (u a) = ub a) :
    (IntermediateField.adjoin k (Set.range ub)).relfinrank
        (IntermediateField.adjoin k (Set.range y)) = N ∧
      ∀ c ∈ IntermediateField.adjoin k (Set.range y),
        IsIntegral (Algebra.adjoin k (Set.range y)) c →
        aeval y Δ * c ∈ Algebra.adjoin k (Set.range y) := by
  obtain ⟨χ, hirr, w295639, w795580, w157548, hΔ⟩ := h.out
  have hI : ∀ P, P ∈ I ↔ aeval y P = 0 := fun P => by rw [← hy]; exact RingHom.mem_ker
  have w990265 : (fun o : Option (Fin n) => Option.elim o (aeval y θ) (fun a => aeval y (u a))) =
      fun o => Option.elim o t ub := by
    funext o
    cases o with
    | none => exact ht
    | some a => exact w108786 a
  have hcomp : ∀ P, aeval y (aeval (fun o => Option.elim o θ u) P) =
      aeval (fun o => Option.elim o t ub) P := fun P => by
    rw [w396100, w990265]
  have w579418 : ∀ P, χ ∣ P → aeval (fun o => Option.elim o t ub) P = 0 := fun P hP => by
    rw [← hcomp]; exact (hI _).1 ((w157548 P).2 hP)
  have w695307 : aeval y Δ = aeval (fun o => Option.elim o t ub) (pderiv none χ) := by
    have := (hI _).1 hΔ
    rw [map_sub, sub_eq_zero, hcomp] at this
    exact this
  have w006960 : aeval y Δ ≠ 0 := fun h0 => h.ne ((hI Δ).2 h0)
  have w083233 : (optionEquivLeft k (Fin n) χ).natDegree = N := by
    rw [natDegree_optionEquivLeft, w795580]
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exfalso
      have h1 : optionEquivLeft k (Fin n) χ = 1 :=
        Polynomial.eq_one_of_monic_natDegree_zero w295639 (w083233.trans h0)
      have h2 : χ = 1 := (optionEquivLeft k (Fin n)).injective (by rw [h1, map_one])
      exact hirr.not_isUnit (h2 ▸ isUnit_one)
    · exact h0
  have hx : AlgebraicIndependent k ub := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro P hP
    by_contra hP0
    have hQ : aeval (fun o => Option.elim o t ub) (rename some P) = 0 := by
      rw [aeval_rename]; exact hP
    have hdvd : χ ∣ rename some P := (w157548 _).1 ((hI _).2 (by rw [hcomp]; exact hQ))
    have h3 := map_dvd (optionEquivLeft k (Fin n)) hdvd
    rw [w294061] at h3
    have h4 := Polynomial.natDegree_le_of_dvd h3 (Polynomial.C_ne_zero.2 hP0)
    rw [Polynomial.natDegree_C, w083233] at h4
    omega
  have : IsIntegrallyClosed (Algebra.adjoin k (Set.range ub)) :=
    IsIntegrallyClosed.of_equiv hx.aevalEquiv.toRingEquiv
  have heqv : ∀ P, hx.mvPolynomialOptionEquivPolynomialAdjoin P =
      (optionEquivLeft k (Fin n) P).map
        (hx.aevalEquiv : MvPolynomial (Fin n) k →+* Algebra.adjoin k (Set.range ub)) :=
    fun P => rfl
  have w000881 : ∀ (s : Ω) P, Polynomial.aeval s (hx.mvPolynomialOptionEquivPolynomialAdjoin P) =
      aeval (fun o => Option.elim o s ub) P := w558367 ub hx
  have w745861 : (hx.mvPolynomialOptionEquivPolynomialAdjoin χ).Monic := by
    rw [heqv]; exact w295639.map _
  have w172587 : Irreducible (hx.mvPolynomialOptionEquivPolynomialAdjoin χ) :=
    (MulEquiv.irreducible_iff hx.mvPolynomialOptionEquivPolynomialAdjoin.toMulEquiv).2 hirr
  have w358694 : Polynomial.aeval t (hx.mvPolynomialOptionEquivPolynomialAdjoin χ) = 0 := by
    rw [w000881]; exact w579418 χ dvd_rfl
  have w552858 : IsIntegral (Algebra.adjoin k (Set.range ub)) t :=
    ⟨_, w745861, by rw [← Polynomial.aeval_def]; exact w358694⟩
  have w485807 : (hx.mvPolynomialOptionEquivPolynomialAdjoin χ).natDegree = N := by
    rw [heqv, Polynomial.natDegree_map_eq_of_injective hx.aevalEquiv.injective, w083233]
  have w170955 : minpoly (IntermediateField.adjoin k (Set.range ub)) t =
      (hx.mvPolynomialOptionEquivPolynomialAdjoin χ).map
        (algebraMap (Algebra.adjoin k (Set.range ub)) (IntermediateField.adjoin k (Set.range ub))) := by
    refine (minpoly.eq_of_irreducible_of_monic ?_ ?_ (w745861.map _)).symm
    · exact (w745861.irreducible_iff_irreducible_map_fraction_map).1 w172587
    · rw [Polynomial.aeval_map_algebraMap]; exact w358694
  have w054024 : minpoly (Algebra.adjoin k (Set.range ub)) t =
      hx.mvPolynomialOptionEquivPolynomialAdjoin χ := by
    have := minpoly.isIntegrallyClosed_eq_field_fractions'
      (IntermediateField.adjoin k (Set.range ub)) w552858
    rw [w170955] at this
    exact (Polynomial.map_injective _ (IsFractionRing.injective (Algebra.adjoin k (Set.range ub))
      (IntermediateField.adjoin k (Set.range ub))) this).symm
  have w197245 : Polynomial.aeval t (Polynomial.derivative
      (minpoly (Algebra.adjoin k (Set.range ub)) t)) = aeval y Δ := by
    rw [w054024, heqv, Polynomial.derivative_map, ← w241309, ← heqv, w000881, w695307]
  have w597214 : ∀ P, aeval y P ∈ Algebra.adjoin k (Set.range y) := fun P => by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩
  have w857003 : ∀ P, aeval y P ∈ IntermediateField.adjoin k (Set.range y) := fun P =>
    IntermediateField.algebra_adjoin_le_adjoin k _ (w597214 P)
  have w204204 : IntermediateField.adjoin k (Set.range ub) ≤ IntermediateField.adjoin k (Set.range y) :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; rw [← w108786]; exact w857003 (u a))
  have w170502 : ∀ P : MvPolynomial (Option (Fin n)) k, aeval (fun o => Option.elim o t ub) P ∈
      IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t} := by
    intro P
    have hle : Algebra.adjoin k (Set.range (fun o : Option (Fin n) => Option.elim o t ub)) ≤
        ((IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t}).restrictScalars
          k).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => exact IntermediateField.mem_adjoin_simple_self _ t
      | some a =>
        exact IntermediateField.algebraMap_mem _
          (⟨ub a, IntermediateField.subset_adjoin k _ ⟨a, rfl⟩⟩ : IntermediateField.adjoin k (Set.range ub))
    exact hle (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  have w035662 : IntermediateField.adjoin k (Set.range y) ≤
      (IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t}).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    obtain ⟨Q, hQ⟩ := h.w348245 i
    have hQ' := (hI _).1 hQ
    rw [map_sub, map_mul, aeval_X, sub_eq_zero, hcomp] at hQ'
    have hyi : y i = aeval (fun o => Option.elim o t ub) Q / aeval y Δ := by
      rw [← hQ', mul_div_cancel_left₀ _ w006960]
    show y i ∈ IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t}
    rw [hyi]
    exact div_mem (w170502 Q) (by rw [w695307]; exact w170502 _)
  have w214820 : IntermediateField.extendScalars w204204 =
      IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t} := by
    apply le_antisymm
    · intro x hx'
      exact w035662 ((IntermediateField.mem_extendScalars w204204).1 hx')
    · rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_extendScalars, ← ht]
      exact w857003 θ
  constructor
  · rw [IntermediateField.relfinrank_eq_finrank_of_le w204204, w214820,
      IntermediateField.adjoin.finrank w552858.tower_top, w170955, w745861.natDegree_map, w485807]
  · intro c hc hint
    have w142370 : c ∈ IntermediateField.adjoin (IntermediateField.adjoin k (Set.range ub)) {t} :=
      w035662 hc
    have hyi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range ub)) (y i) := by
      intro i
      obtain ⟨ψ, w680730, hψ⟩ := h.int i
      refine ⟨hx.mvPolynomialOptionEquivPolynomialAdjoin ψ, ?_, ?_⟩
      · rw [heqv]; exact w680730.map _
      · rw [← Polynomial.aeval_def, w000881]
        have h5 := (hI _).1 hψ
        rw [w396100, aeval_X] at h5
        have w387987 : (fun o : Option (Fin n) => Option.elim o (y i) (fun a => aeval y (u a))) =
            fun o => Option.elim o (y i) ub := by
          funext o
          cases o with
          | none => rfl
          | some a => exact w108786 a
        rw [w387987] at h5
        exact h5
    have hBint : ∀ b ∈ Algebra.adjoin k (Set.range y),
        IsIntegral (Algebra.adjoin k (Set.range ub)) b := by
      intro b hb
      have hle : Algebra.adjoin k (Set.range y) ≤
          (integralClosure (Algebra.adjoin k (Set.range ub)) Ω).restrictScalars k := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact hyi i
      exact hle hb
    have hAB : Algebra.adjoin k (Set.range ub) ≤ Algebra.adjoin k (Set.range y) :=
      Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; rw [← w108786]; exact w597214 (u a))
    let _ : Algebra (Algebra.adjoin k (Set.range ub)) (Algebra.adjoin k (Set.range y)) :=
      (Subalgebra.inclusion hAB).toAlgebra
    have : IsScalarTower (Algebra.adjoin k (Set.range ub)) (Algebra.adjoin k (Set.range y)) Ω :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : Algebra.IsIntegral (Algebra.adjoin k (Set.range ub)) (Algebra.adjoin k (Set.range y)) :=
      ⟨fun b => (isIntegral_algHom_iff (IsScalarTower.toAlgHom (Algebra.adjoin k (Set.range ub))
        (Algebra.adjoin k (Set.range y)) Ω) (fun a b h => Subtype.val_injective h)).1
          (hBint b b.2)⟩
    have w970366 : IsIntegral (Algebra.adjoin k (Set.range ub)) c := isIntegral_trans c hint
    have key := w462702 (K := IntermediateField.adjoin k (Set.range ub)) t w552858
      (by rw [w197245]; exact w006960) c w142370 w970366
    rw [w197245] at key
    have w400025 : (Algebra.adjoin (Algebra.adjoin k (Set.range ub)) {t}).restrictScalars k ≤
        Algebra.adjoin k (Set.range y) := by
      rw [← Algebra.adjoin_union_eq_adjoin_adjoin, Algebra.adjoin_le_iff]
      rintro _ (⟨a, rfl⟩ | rfl)
      · rw [← w108786]; exact w597214 (u a)
      · rw [← ht]; exact w597214 θ
    exact w400025 key

theorem w289150.v966035 (h : w289150 I u θ Δ N) {Ω : Type} [Field Ω] [Algebra k Ω] {y : σ → Ω} (hy : w001567 k y = I) :
    (adjoin k (Set.range fun a => aeval y (u a))).relfinrank (adjoin k (Set.range y)) = N ∧
    ∀ c ∈ adjoin k (Set.range y), IsIntegral (Algebra.adjoin k (Set.range y)) c →
      aeval y Δ * c ∈ Algebra.adjoin k (Set.range y) :=
  w981492 h hy _ rfl _ (fun _ => rfl)
theorem w784619 {ι Ω : Type} [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hk : ∀ c : k, algebraMap k Ω c ∈ O) (x : ι → Ω) (hx : ∀ i, x i ∈ O) (P : MvPolynomial ι k) :
    aeval x P ∈ O := by
  induction P using MvPolynomial.induction_on
  next a => simpa using hk a
  next p q hp hq => simpa using add_mem hp hq
  next p i hp => simpa using mul_mem hp (hx i)

theorem w760799 {ι Ω : Type} [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hk : ∀ c : k, algebraMap k Ω c ∈ O) (x x' : ι → Ω) (hx : ∀ i, x i ∈ O) (hx' : ∀ i, x' i ∈ O)
    (hd : ∀ i, O.valuation (x' i - x i) < 1) (P : MvPolynomial ι k) :
    O.valuation (aeval x' P - aeval x P) < 1 := by
  induction P using MvPolynomial.induction_on
  next a => simp
  next p q hp hq =>
    have e : aeval x' (p + q) - aeval x (p + q) = (aeval x' p - aeval x p) + (aeval x' q - aeval x q) := by
      simp only [map_add]; ring
    rw [e]
    exact Valuation.map_add_lt _ hp hq
  next p i hp =>
    have e : aeval x' (p * X i) - aeval x (p * X i) =
        (aeval x' p - aeval x p) * x' i + aeval x p * (x' i - x i) := by
      simp only [map_mul, aeval_X]; ring
    rw [e]
    have h1 : O.valuation ((aeval x' p - aeval x p) * x' i) < 1 := by
      rw [Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr (hx' i))) hp
    have h2 : O.valuation (aeval x p * (x' i - x i)) < 1 := by
      rw [Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).mpr (w784619 O hk x hx p))) (hd i)
    exact Valuation.map_add_lt _ h1 h2

theorem w673502 {ι Ω : Type} [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω)
    (hk : ∀ c : k, algebraMap k Ω c ∈ O) (U : ι → Ω) (hU : ∀ i, U i ∈ O) (s s' : Ω) (hs : s ∈ O)
    (hs' : s' ∈ O) (P : MvPolynomial (Option ι) k) : ∃ e ∈ O,
    aeval (fun o => Option.elim o s' U) P - aeval (fun o => Option.elim o s U) P -
      (s' - s) * aeval (fun o => Option.elim o s U) (pderiv none P) = (s' - s) ^ 2 * e := by
  have hW : ∀ o : Option ι, Option.elim o s U ∈ O := fun o => by cases o <;> simp [hs, hU]
  induction P using MvPolynomial.induction_on
  next a =>
    exact ⟨0, zero_mem O, by simp⟩
  next p q hp hq =>
    obtain ⟨e1, he1, h1⟩ := hp
    obtain ⟨e2, w441559, h2⟩ := hq
    refine ⟨e1 + e2, add_mem he1 w441559, ?_⟩
    simp only [map_add]
    linear_combination h1 + h2
  next p j hp =>
    obtain ⟨e, he, h⟩ := hp
    cases j with
    | none =>
      refine ⟨aeval (fun o => Option.elim o s U) (pderiv none p) + e * s',
        add_mem (w784619 O hk _ hW _) (mul_mem he hs'), ?_⟩
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, pderiv_X_self, map_add, aeval_X, map_one,
        Option.elim_none]
      linear_combination s' * h
    | some i =>
      refine ⟨e * U i, mul_mem he (hU i), ?_⟩
      have h0 : pderiv (none : Option ι) (X (some i) : MvPolynomial (Option ι) k) = 0 :=
        pderiv_X_of_ne (Option.some_ne_none i)
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, aeval_X, h0, map_zero, Option.elim_some, Option.elim_none]
      linear_combination U i * h
theorem w289150.w305471 (h : w289150 I u θ Δ N) {Ω : Type} [Field Ω] [Algebra k Ω] {y y' : σ → Ω} (hy : I ≤ w001567 k y)
    (hy' : I ≤ w001567 k y') (hu : ∀ a, aeval y' (u a) = aeval y (u a)) {O : ValuationSubring Ω} {D} (hc : w082618 O y D) (hD : Δ ∉ D)
    (hn : ∀ i, O.valuation (y' i - y i) < 1) : y' = y := by
  obtain ⟨hk, w598112, hD'⟩ := hc
  obtain ⟨χ, -, -, -, hχ, hΔ⟩ := h.out
  have w452849 : ∀ i, y' i ∈ O := fun i => by
    have := add_mem (w598112 i) ((O.valuation_le_one_iff _).mp (hn i).le)
    simpa using this
  have comp : ∀ (x : σ → Ω) (P : MvPolynomial (Option (Fin n)) k),
      aeval x (aeval (fun o => Option.elim o θ u) P) =
        aeval (fun o => Option.elim o (aeval x θ) (fun a => aeval x (u a))) P := by
    intro x P
    rw [show (fun o : Option (Fin n) => Option.elim o (aeval x θ) (fun a => aeval x (u a))) =
      fun o => aeval x (Option.elim o θ u) from by funext o; cases o <;> rfl]
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have ker : ∀ x : σ → Ω, I ≤ w001567 k x → ∀ P ∈ I, aeval x P = 0 := fun x hx P hP => RingHom.mem_ker.mp (hx hP)
  have h0 : aeval (fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a))) χ = 0 := by
    rw [← comp]; exact ker y hy _ ((hχ χ).mpr dvd_rfl)
  have w918091 : aeval (fun o => Option.elim o (aeval y' θ) (fun a => aeval y (u a))) χ = 0 := by
    have := comp y' χ
    simp only [hu] at this
    rw [← this]; exact ker y' hy' _ ((hχ χ).mpr dvd_rfl)
  have hd : aeval y Δ = aeval (fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a))) (pderiv none χ) := by
    rw [← comp]; have := ker y hy _ hΔ; rwa [map_sub, sub_eq_zero] at this
  have hd' : aeval y' Δ = aeval (fun o => Option.elim o (aeval y' θ) (fun a => aeval y (u a))) (pderiv none χ) := by
    have e := comp y' (pderiv none χ)
    simp only [hu] at e
    rw [← e]; have := ker y' hy' _ hΔ; rwa [map_sub, sub_eq_zero] at this
  have hv1 : O.valuation (aeval y Δ) = 1 :=
    le_antisymm ((O.valuation_le_one_iff _).mpr (w784619 O hk y w598112 Δ))
      (not_lt.mp fun hlt => hD ((hD' Δ).mpr hlt))
  have hδ : O.valuation (aeval y' θ - aeval y θ) < 1 := w760799 O hk y y' w598112 w452849 hn θ
  obtain ⟨e, w578394, he⟩ := w673502 O hk (fun a => aeval y (u a))
    (fun a => w784619 O hk y w598112 (u a)) (aeval y θ) (aeval y' θ)
    (w784619 O hk y w598112 θ) (w784619 O hk y' w452849 θ) χ
  rw [h0, w918091, ← hd] at he
  have w654578 : aeval y' θ = aeval y θ := by
    by_contra w713276
    have hne' : aeval y' θ - aeval y θ ≠ 0 := sub_ne_zero.mpr w713276
    have hb : aeval y Δ = -((aeval y' θ - aeval y θ) * e) := by
      apply mul_left_cancel₀ hne'
      linear_combination -he
    rw [hb, Valuation.map_neg, Valuation.map_mul] at hv1
    have : O.valuation (aeval y' θ - aeval y θ) * O.valuation e < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr w578394)) hδ
    rw [hv1] at this
    exact lt_irrefl _ this
  have w721516 : aeval y' Δ = aeval y Δ := by rw [hd', hd, w654578]
  have w647932 : aeval y Δ ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hv1
    exact zero_ne_one hv1
  funext i
  obtain ⟨Q, hQ⟩ := h.w348245 i
  have e1 : aeval y Δ * y i = aeval (fun o => Option.elim o (aeval y θ) (fun a => aeval y (u a))) Q := by
    rw [← comp]; have := ker y hy _ hQ; rwa [map_sub, map_mul, aeval_X, sub_eq_zero] at this
  have e2 : aeval y' Δ * y' i = aeval (fun o => Option.elim o (aeval y' θ) (fun a => aeval y (u a))) Q := by
    have e := comp y' Q
    simp only [hu] at e
    rw [← e]; have := ker y' hy' _ hQ; rwa [map_sub, map_mul, aeval_X, sub_eq_zero] at this
  rw [w721516, w654578, ← e1] at e2
  exact mul_left_cancel₀ w647932 e2
theorem w107649 {R S τ : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial (Option τ) R) :
    optionEquivLeft S τ (map f P) = Polynomial.map (map f) (optionEquivLeft R τ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp]

theorem w692194 {R τ : Type} [CommRing R] (P : MvPolynomial (Option τ) R) :
    optionEquivLeft R τ (pderiv none P) = Polynomial.derivative (optionEquivLeft R τ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    rw [Derivation.leibniz, map_add, map_mul, Polynomial.derivative_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp]
    cases o <;> simp [pderiv_X] <;> ring

theorem w187380 (V : ValuationSubring w687479) : w657514 V 0 = 0 := by
  unfold w657514; rw [dif_pos V.zero_mem]; exact map_zero _

theorem w045220 (V : ValuationSubring w687479) {ι : Type} (P : MvPolynomial ι w687479) (m : ι →₀ ℕ) :
    (w296764 V P).coeff m = w657514 V (P.coeff m) := by
  classical
  unfold w296764
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.mp hm, w187380]

theorem w015268 (V : ValuationSubring w687479) {ι : Type} (P : MvPolynomial ι V) :
    w296764 V (map (algebraMap V w687479) P) = map (IsLocalRing.residue V) P := by
  ext m
  rw [w045220, coeff_map, coeff_map]
  unfold w657514
  have hm : (algebraMap V w687479) (P.coeff m) ∈ V := (P.coeff m).2
  rw [dif_pos hm]
  rfl

theorem w252401 (V : ValuationSubring w687479) {ι : Type} {P : MvPolynomial ι w687479} (h : w600930 V P) :
    ∃ P' : MvPolynomial ι V, map (algebraMap V w687479) P' = P := by
  have : P ∈ Set.range (map (algebraMap V w687479) : MvPolynomial ι V →+* _) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hc
    exact ⟨⟨_, h m⟩, rfl⟩
  exact this

theorem w300912 (V : ValuationSubring w687479) (ι : Type) :
    Function.Injective (map (algebraMap V w687479) : MvPolynomial ι V →+* MvPolynomial ι w687479) :=
  map_injective _ Subtype.val_injective

theorem w190349 (V : ValuationSubring w687479) {ι : Type} (J : Ideal (MvPolynomial ι w687479)) :
    w865197 V J = Ideal.map (map (IsLocalRing.residue V)) (Ideal.comap (map (algebraMap V w687479)) J) := by
  unfold w865197
  rw [Ideal.map]
  congr 1
  ext x
  constructor
  · rintro ⟨P, ⟨hI, hV⟩, rfl⟩
    obtain ⟨P', rfl⟩ := w252401 V hV
    exact ⟨P', hI, (w015268 V P').symm⟩
  · rintro ⟨P', hP', rfl⟩
    exact ⟨map (algebraMap V w687479) P', ⟨hP', fun m => by rw [coeff_map]; exact (P'.coeff m).2⟩,
      w015268 V P'⟩

theorem w953541 (V : ValuationSubring w687479) {ι : Type} (J : Ideal (MvPolynomial ι w687479))
    (x : MvPolynomial ι (w771037 V)) :
    x ∈ w865197 V J ↔ ∃ j : MvPolynomial ι V, map (algebraMap V w687479) j ∈ J ∧ map (IsLocalRing.residue V) j = x := by
  rw [w190349, Ideal.mem_map_iff_of_surjective _ (map_surjective _ IsLocalRing.residue_surjective)]
  rfl

theorem w265046 {R S τ : Type} [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Injective f)
    {c P : MvPolynomial (Option τ) R} (hc : (optionEquivLeft R τ c).Monic) (h : map f c ∣ map f P) : c ∣ P := by
  rw [← map_dvd_iff (optionEquivLeft R τ), ← Polynomial.modByMonic_eq_zero_iff_dvd hc]
  apply Polynomial.map_injective (map f) (map_injective f hf)
  rw [Polynomial.map_modByMonic _ hc, Polynomial.map_zero, ← w107649, ← w107649,
    Polynomial.modByMonic_eq_zero_iff_dvd, map_dvd_iff]
  · exact h
  · rw [w107649]; exact hc.map _

theorem w507511 (V : ValuationSubring w687479) {ι : Type} (J : Ideal (MvPolynomial ι w687479))
    (j : MvPolynomial ι V) (h : map (algebraMap V w687479) j ∈ J) : map (IsLocalRing.residue V) j ∈ w865197 V J :=
  (w953541 V J _).mpr ⟨j, h, rfl⟩

theorem w471704 {R S τ : Type} [CommRing R] [CommRing S] {n : ℕ} (f : R →+* S)
    (t : MvPolynomial τ R) (w : Fin n → MvPolynomial τ R) (P : MvPolynomial (Option (Fin n)) R) :
    aeval (fun o => Option.elim o (map f t) fun a => map f (w a)) (map f P) =
      map f (aeval (fun o => Option.elim o t w) P) := by
  have w990265 : (fun o : Option (Fin n) => Option.elim o (map f t) fun a => map f (w a)) =
      fun o => map f (Option.elim o t w) := by
    funext o; cases o <;> rfl
  rw [w990265, aeval_eq_bind₁, aeval_eq_bind₁, map_bind₁]

theorem w336200 {R S τ : Type} [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Injective f)
    {P : MvPolynomial (Option τ) R} (h : (optionEquivLeft S τ (map f P)).Monic) : (optionEquivLeft R τ P).Monic := by
  rw [w107649] at h
  exact Polynomial.monic_of_injective (map_injective f hf) h

theorem w972443 {R τ ι : Type} [CommRing R] (J : Ideal (MvPolynomial τ R)) (e : ι → MvPolynomial τ R)
    (D : MvPolynomial τ R) (d : MvPolynomial ι R) (hD : D - aeval e d ∈ J) (k : ℕ) : D ^ k - aeval e (d ^ k) ∈ J := by
  rw [map_pow]
  obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow D (aeval e d) k
  rw [hc]
  exact J.mul_mem_right _ hD

theorem w884556 {R τ ι : Type} [CommRing R] (J : Ideal (MvPolynomial τ R)) (C0 : Ideal (MvPolynomial ι R))
    (e : ι → MvPolynomial τ R) (D : MvPolynomial τ R) (d : MvPolynomial ι R) (hD : D - aeval e d ∈ J)
    (w747348 w583709 : MvPolynomial τ R) (h1 : ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ C0 ∧ D ^ M * w747348 - aeval e q ∈ J)
    (h2 : ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ C0 ∧ D ^ M * w583709 - aeval e q ∈ J) :
    ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ C0 ∧ D ^ M * (w747348 + w583709) - aeval e q ∈ J := by
  obtain ⟨w064955, w087246, w094685, h1⟩ := h1
  obtain ⟨M2, w105579, w423175, h2⟩ := h2
  have p1 := w972443 J e D d hD w064955
  have p2 := w972443 J e D d hD M2
  refine ⟨w064955 + M2, d ^ M2 * w087246 + d ^ w064955 * w105579, C0.add_mem (C0.mul_mem_left _ w094685) (C0.mul_mem_left _ w423175), ?_⟩
  have hx : D ^ (w064955 + M2) * (w747348 + w583709) - aeval e (d ^ M2 * w087246 + d ^ w064955 * w105579) =
      D ^ M2 * (D ^ w064955 * w747348 - aeval e w087246) + (D ^ M2 - aeval e (d ^ M2)) * aeval e w087246 +
        (D ^ w064955 * (D ^ M2 * w583709 - aeval e w105579) + (D ^ w064955 - aeval e (d ^ w064955)) * aeval e w105579) := by
    simp only [map_add, map_mul, map_pow]; ring
  rw [hx]
  exact J.add_mem (J.add_mem (J.mul_mem_left _ h1) (J.mul_mem_right _ p2))
    (J.add_mem (J.mul_mem_left _ h2) (J.mul_mem_right _ p1))

theorem w503541 {R τ ι : Type} [CommRing R] (J : Ideal (MvPolynomial τ R))
    (e : ι → MvPolynomial τ R) (D : MvPolynomial τ R) (d : MvPolynomial ι R) (hD : D - aeval e d ∈ J)
    (Q : τ → MvPolynomial ι R) (hQ : ∀ i, D * X i - aeval e (Q i) ∈ J) (b : MvPolynomial τ R) :
    ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ (⊤ : Ideal (MvPolynomial ι R)) ∧ D ^ M * b - aeval e q ∈ J := by
  induction b using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, trivial, by simp [algebraMap_eq]⟩
  | add p q hp hq => exact w884556 J ⊤ e D d hD p q hp hq
  | mul_X p i hp =>
    obtain ⟨M, q, -, h⟩ := hp
    refine ⟨M + 1, q * Q i, trivial, ?_⟩
    have hx : D ^ (M + 1) * (p * X i) - aeval e (q * Q i) =
        (D ^ M * p) * (D * X i - aeval e (Q i)) + aeval e (Q i) * (D ^ M * p - aeval e q) := by
      rw [map_mul]; ring
    rw [hx]
    exact J.add_mem (J.mul_mem_left _ (hQ i)) (J.mul_mem_left _ h)

theorem w349250 {R τ ι : Type} [CommRing R] (J : Ideal (MvPolynomial τ R))
    (e : ι → MvPolynomial τ R) (D : MvPolynomial τ R) (d : MvPolynomial ι R) (hD : D - aeval e d ∈ J)
    (Q : τ → MvPolynomial ι R) (hQ : ∀ i, D * X i - aeval e (Q i) ∈ J) (a : Ideal R) (b : MvPolynomial τ R)
    (hb : b ∈ Ideal.map (C : R →+* MvPolynomial τ R) a) :
    ∃ (M : ℕ) (q : MvPolynomial ι R), q ∈ Ideal.map (C : R →+* MvPolynomial ι R) a ∧ D ^ M * b - aeval e q ∈ J := by
  have hc := mem_map_C_iff.mp hb
  rw [as_sum b]
  refine Finset.sum_induction _ (fun b => ∃ (M : ℕ) (q : MvPolynomial ι R),
      q ∈ Ideal.map (C : R →+* MvPolynomial ι R) a ∧ D ^ M * b - aeval e q ∈ J)
    (fun x y hx hy => w884556 J _ e D d hD x y hx hy) ⟨0, 0, Ideal.zero_mem _, by simp⟩ ?_
  intro m _
  obtain ⟨M, r, -, h⟩ := w503541 J e D d hD Q hQ (monomial m 1)
  refine ⟨M, C (b.coeff m) * r, Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hc m)), ?_⟩
  have hx : D ^ M * monomial m (b.coeff m) - aeval e (C (b.coeff m) * r) =
      C (b.coeff m) * (D ^ M * monomial m 1 - aeval e r) := by
    rw [map_mul, aeval_C, algebraMap_eq, ← mul_one (b.coeff m), ← C_mul_monomial, mul_one]; ring
  rw [hx]
  exact J.mul_mem_left _ h

theorem w111036 {K τ : Type} [Field K] (c : MvPolynomial (Option τ) K) (hc : (optionEquivLeft K τ c).Monic)
    (hu : ¬ IsUnit c) (hN : ∀ p : ℕ, p.Prime → (p : K) = 0 → c.degreeOf none < p) : ¬ c ∣ pderiv none c := by
  intro hd
  rw [← map_dvd_iff (optionEquivLeft K τ), w692194] at hd
  set F := optionEquivLeft K τ c with hF
  have w795580 : F.natDegree = c.degreeOf none := natDegree_optionEquivLeft _ _
  rcases Nat.eq_zero_or_pos F.natDegree with h0 | hpos
  · apply hu
    have h1 : F = 1 := hc.natDegree_eq_zero.mp h0
    have : c = 1 := (optionEquivLeft K τ).injective (by rw [← hF, h1, map_one])
    rw [this]; exact isUnit_one
  obtain ⟨k, hk⟩ : ∃ k, F.natDegree = k + 1 := ⟨F.natDegree - 1, by omega⟩
  have hK : ((k + 1 : ℕ) : K) ≠ 0 := by
    intro h0
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hp
    · have h1 := (CharP.cast_eq_zero_iff K (ringChar K) (k + 1)).mp h0
      have h2 := hN _ hp (ringChar.Nat.cast_ringChar)
      have h3 := Nat.le_of_dvd (by omega) h1
      omega
    · have h1 := (CharP.cast_eq_zero_iff K (ringChar K) (k + 1)).mp h0
      rw [hp] at h1
      have := Nat.eq_zero_of_zero_dvd h1
      omega
  have w197245 : Polynomial.derivative F ≠ 0 := by
    intro h0
    have := congrArg (fun g => Polynomial.coeff g k) h0
    simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at this
    rw [← hk, hc.coeff_natDegree, one_mul] at this
    apply hK
    have h2 : ((k : MvPolynomial τ K) + 1) = C (((k + 1 : ℕ) : K)) := by simp
    rw [h2] at this
    exact (C_eq_zero).mp this
  have h1 := Polynomial.natDegree_le_of_dvd hd w197245
  have h2 := Polynomial.natDegree_derivative_lt (p := F) (by omega)
  omega

theorem w289150.v040221 {I : Ideal (MvPolynomial σ w687479)} {u : Fin n → _} {θ Δ} (h : w289150 I u θ Δ N) :
    v372819 fun V => w289150 (w865197 V I) (fun a => w296764 V (u a)) (w296764 V θ) (w296764 V Δ) N := by
  obtain ⟨χ, hirr, w295639, w795580, hiff, hΔ⟩ := h.out
  choose ψ w680730 hψ using h.int
  choose Q hQ using h.w348245
  have key := v372819.v873474 (v372819.w554971 χ) (v372819.v873474 (v372819.w554971 θ) (v372819.v873474 (v372819.w554971 Δ)
    (v372819.v873474 (v372819.all (q := fun a V => w600930 V (u a)) fun a => v372819.w554971 (u a))
    (v372819.v873474 (v372819.all (q := fun i V => w600930 V (ψ i)) fun i => v372819.w554971 (ψ i))
    (v372819.v873474 (v372819.all (q := fun i V => w600930 V (Q i)) fun i => v372819.w554971 (Q i))
    (v372819.v873474 (w446126 hirr) (v372819.v873474 (w135795 h.ne) (v372819.w641148 N))))))))
  obtain ⟨m, hm, hk⟩ := key
  refine ⟨m, hm, fun p hp w527694 V hV => ?_⟩
  obtain ⟨w460252, w636478, w076518, huV, w251723, w656565, w820398, ⟨-, w713276⟩, w619423⟩ := hk p hp w527694 V hV
  obtain ⟨χ', rfl⟩ := w252401 V w460252
  obtain ⟨θ', rfl⟩ := w252401 V w636478
  obtain ⟨Δ', rfl⟩ := w252401 V w076518
  choose u' hu' using fun a => w252401 V (huV a)
  choose ψ' hψ' using fun i => w252401 V (w251723 i)
  choose Q' hQ' using fun i => w252401 V (w656565 i)
  obtain rfl : u = fun a => map (algebraMap V w687479) (u' a) := funext fun a => (hu' a).symm
  obtain rfl : ψ = fun i => map (algebraMap V w687479) (ψ' i) := funext fun i => (hψ' i).symm
  obtain rfl : Q = fun i => map (algebraMap V w687479) (Q' i) := funext fun i => (hQ' i).symm
  simp only [w015268] at w820398 w713276 ⊢
  have hinj := w300912 V
  have w690994 := w336200 _ Subtype.val_injective w295639
  have w903800 : (optionEquivLeft (w771037 V) (Fin n) (map (IsLocalRing.residue V) χ')).Monic := by
    rw [w107649]; exact w690994.map _
  have w237745 : degreeOf none (map (IsLocalRing.residue V) χ') = N := by
    rw [← natDegree_optionEquivLeft, w107649, w690994.natDegree_map, natDegree_optionEquivLeft]
    rw [← natDegree_optionEquivLeft, w107649, w690994.natDegree_map, natDegree_optionEquivLeft] at w795580
    exact w795580
  set J' := Ideal.comap (map (algebraMap V w687479) : MvPolynomial σ V →+* _) I with hJ'
  set e' : Option (Fin n) → MvPolynomial σ V := fun o => Option.elim o θ' u' with w681963
  have hD : Δ' - aeval e' (pderiv none χ') ∈ J' := by
    rw [Ideal.mem_comap, map_sub, ← w471704, ← pderiv_map]; exact hΔ
  have w686241 : ∀ i, Δ' * X i - aeval e' (Q' i) ∈ J' := by
    intro i
    rw [Ideal.mem_comap, map_sub, map_mul, map_X, ← w471704]; exact hQ i
  refine ⟨⟨map (IsLocalRing.residue V) χ', w820398, w903800, w237745, ?_, ?_⟩, w713276, ?_, ?_⟩
  · intro w497977
    constructor
    · intro hmem
      obtain ⟨P', rfl⟩ := map_surjective _ IsLocalRing.residue_surjective w497977
      rw [w471704, w953541] at hmem
      obtain ⟨j, w187398, hj⟩ := hmem
      have hE : aeval e' P' - j ∈ Ideal.map (C : V →+* MvPolynomial σ V) (RingHom.ker (IsLocalRing.residue V)) := by
        rw [← ker_map, RingHom.mem_ker, map_sub, hj, sub_self]
      obtain ⟨M, q, hq, hMq⟩ := w349250 J' e' Δ' (pderiv none χ') hD Q' w686241 _ _ hE
      have w462571 := w972443 J' e' Δ' (pderiv none χ') hD M
      have w138800 : j ∈ J' := w187398
      have w660186 : aeval e' (pderiv none χ' ^ M * P' - q) ∈ J' := by
        have hx : aeval e' (pderiv none χ' ^ M * P' - q) =
            -((Δ' ^ M - aeval e' (pderiv none χ' ^ M)) * aeval e' P') + (Δ' ^ M * (aeval e' P' - j) - aeval e' q)
              + Δ' ^ M * j := by
          rw [map_sub, map_mul]; ring
        rw [hx]
        exact J'.add_mem (J'.add_mem (J'.neg_mem (J'.mul_mem_right _ w462571)) hMq) (J'.mul_mem_left _ w138800)
      have w672845 : map (algebraMap V w687479) χ' ∣ map (algebraMap V w687479) (pderiv none χ' ^ M * P' - q) := by
        rw [← hiff, w471704]; exact w660186
      have w458488 := map_dvd (map (IsLocalRing.residue V))
        (w265046 _ Subtype.val_injective w690994 w672845)
      have w190203 : map (IsLocalRing.residue V) q = 0 := by
        rw [← RingHom.mem_ker, ker_map]; exact hq
      rw [map_sub, w190203, sub_zero, map_mul, map_pow, ← pderiv_map] at w458488
      have hpr := w820398.prime
      rcases hpr.dvd_or_dvd w458488 with h1 | h1
      · exfalso
        refine w111036 _ w903800 w820398.not_isUnit ?_ (hpr.dvd_of_dvd_pow h1)
        rw [w237745]; exact w619423
      · exact h1
    · rintro ⟨G, rfl⟩
      rw [map_mul]
      apply Ideal.mul_mem_right
      rw [w471704]
      apply w507511
      rw [← w471704]
      exact (hiff _).mpr dvd_rfl
  · rw [pderiv_map, w471704, ← map_sub]
    apply w507511
    rw [map_sub, ← w471704, ← pderiv_map]; exact hΔ
  · intro i
    refine ⟨map (IsLocalRing.residue V) (ψ' i), ?_, ?_⟩
    · rw [w107649]; exact (w336200 _ Subtype.val_injective (w680730 i)).map _
    · rw [← map_X (IsLocalRing.residue V) i, w471704]
      apply w507511
      rw [← w471704, map_X]; exact hψ i
  · intro i
    refine ⟨map (IsLocalRing.residue V) (Q' i), ?_⟩
    rw [w471704, ← map_X (IsLocalRing.residue V) i, ← map_mul, ← map_sub]
    apply w507511
    rw [map_sub, map_mul, map_X, ← w471704]; exact hQ i

theorem w494260 {B K : Type} [CommRing B] [IsDomain B] [Field K] [Algebra B K] [IsFractionRing B K] {f g : B} (h0 : f ≠ 0)
    (hf : ∀ c : K, IsIntegral B c → f • c ∈ (algebraMap B K).range ∧ g • c ∈ (algebraMap B K).range)
    (h : ∀ a, f ∣ g * a → f ∣ a) : IsIntegrallyClosed B := by
  rw [isIntegrallyClosed_iff K]
  intro c hc
  obtain ⟨⟨w747348, hb1⟩, ⟨w583709, hb2⟩⟩ := hf c hc
  rw [Algebra.smul_def] at hb1 hb2
  have hinj := IsFractionRing.injective B K
  have key : g * w747348 = f * w583709 := by
    apply hinj
    rw [map_mul, map_mul, hb1, hb2]
    ring
  obtain ⟨a, ha⟩ := h w747348 ⟨w583709, key⟩
  refine ⟨a, ?_⟩
  have w029106 : algebraMap B K f ≠ 0 := by
    intro h1
    exact h0 (hinj (by rw [h1, map_zero]))
  apply mul_left_cancel₀ w029106
  rw [← map_mul, ← ha, hb1]
end

section
variable {k : Type} [Field k] [IsAlgClosed k] {Ω : Type} [Field Ω] [Algebra k Ω]
theorem w360892 (S : w593071 k) (y : S.ι → Ω) (hy : S.v893965 y) (u : Fin S.n → S.R)
    (hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y (u a))) (y i)) :
    AlgebraicIndependent k (fun a => aeval y (u a)) := by
  classical
  set A' := Algebra.adjoin k (Set.range fun a => aeval y (u a)) with hA'
  let D' : Subalgebra A' Ω := Algebra.adjoin A' (Set.range y)
  have w647639 : Algebra.IsIntegral A' D' := Algebra.IsIntegral.adjoin (by rintro _ ⟨i, rfl⟩; exact hi i)
  let w261256 : Fin S.n → D' := fun j => ⟨y (.inl j), Algebra.subset_adjoin ⟨_, rfl⟩⟩
  have w380773 : AlgebraicIndependent k (fun j => y (.inl j)) := by
    rw [algebraicIndependent_iff]
    intro p hp
    apply S.indep
    rw [← hy]
    show aeval y (rename Sum.inl p) = 0
    rw [aeval_rename]; exact hp
  have w186460 : AlgebraicIndependent k w261256 := by
    apply AlgebraicIndependent.of_comp ((D'.val).restrictScalars k)
    exact w380773
  have h1 : Cardinal.mk (Fin S.n) ≤ Algebra.trdeg k D' := w186460.cardinalMk_le_trdeg
  have w596599 : FaithfulSMul A' D' := (faithfulSMul_iff_algebraMap_injective A' D').mpr
    (fun a b h => by
      have h' := congrArg (fun z : D' => (z : Ω)) h
      exact Subtype.ext h')
  have h2 : Algebra.trdeg k A' + Algebra.trdeg A' D' = Algebra.trdeg k D' := trdeg_add_eq k A' (A := D')
  have h3 : Algebra.trdeg A' D' = 0 := by
    have : Algebra.IsAlgebraic A' D' := inferInstance
    exact _root_.trdeg_eq_zero
  rw [h3, add_zero] at h2
  let w871664 : Fin S.n → A' := fun a => ⟨aeval y (u a), Algebra.subset_adjoin ⟨a, rfl⟩⟩
  have htop : Algebra.adjoin k (Set.range w871664) = ⊤ := by
    rw [← Algebra.adjoin_adjoin_coe_preimage (R := k) (s := Set.range fun a => aeval y (u a))]
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_preimage, w871664]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, ha⟩; exact ⟨a, Subtype.ext ha⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range w871664)) A' := ⟨fun a => by
    have ha : a ∈ Algebra.adjoin k (Set.range w871664) := htop ▸ Algebra.mem_top
    exact isAlgebraic_algebraMap (⟨a, ha⟩ : Algebra.adjoin k (Set.range w871664))⟩
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k w871664 (h2 ▸ h1)
  exact hb.1.map' (f := A'.val) Subtype.val_injective

theorem w597763 (A K L : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] (x : L) (hx : Algebra.adjoin K {x} = ⊤) (hAx : IsIntegral A x) (c : L)
    (hc : IsIntegral A c) :
    Polynomial.aeval x (Polynomial.derivative (minpoly A x)) * c ∈ Algebra.adjoin A {x} := by
  have hD := traceForm_dualSubmodule_adjoin A K hx hAx
  have w159613 : minpoly K x = (minpoly A x).map (algebraMap A K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K hAx
  have w197245 : Polynomial.aeval x (Polynomial.derivative (minpoly K x)) =
      Polynomial.aeval x (Polynomial.derivative (minpoly A x)) := by
    rw [w159613, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap]
  have w713276 : Polynomial.aeval x (Polynomial.derivative (minpoly K x)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable K x).aeval_derivative_ne_zero (minpoly.aeval K x)
  have w643909 : c ∈ (Algebra.traceForm K L).dualSubmodule (Subalgebra.toSubmodule (Algebra.adjoin A {x})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro b hb
    have w521748 : IsIntegral A b := by
      have h1 := Algebra.IsIntegral.adjoin (R := A) (S := ({x} : Set L)) (by simpa using hAx)
      exact (h1.isIntegral (⟨b, hb⟩ : Algebra.adjoin A {x})).map (Algebra.adjoin A {x}).val
    have hint : IsIntegral A (Algebra.trace K L (c * b)) := Algebra.isIntegral_trace (hc.mul w521748)
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [Algebra.traceForm_apply, ← ha]
    exact ⟨a, by simp [Algebra.algebraMap_eq_smul_one]⟩
  rw [hD] at w643909
  obtain ⟨b, hb, hbc⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mp w643909
  rw [← w197245, ← hbc, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ w713276, one_mul]
  exact hb
theorem w073122 [CharZero k] (s : Set Ω) (hA : IsIntegrallyClosed (Algebra.adjoin k s)) (t c : Ω)
    (ht : IsIntegral (Algebra.adjoin k s) t) (hc : IsIntegral (Algebra.adjoin k s) c)
    (hmem : c ∈ IntermediateField.adjoin (IntermediateField.adjoin k s) {t}) :
    Polynomial.aeval t (Polynomial.derivative (minpoly (Algebra.adjoin k s) t)) * c ∈
      Algebra.adjoin (Algebra.adjoin k s) {t} := by
  have w239072 := IntermediateField.algebra_adjoin_le_adjoin k s
  have w157548 : ∀ z ∈ IntermediateField.adjoin k s, ∃ r ∈ Algebra.adjoin k s, ∃ q ∈ Algebra.adjoin k s, z = r / q :=
    fun z hz => IntermediateField.mem_adjoin_iff_div.1 hz
  generalize Algebra.adjoin k s = A at *
  generalize IntermediateField.adjoin k s = K at *
  have := hA
  let φ : A →+* K :=
    { toFun := fun a => ⟨a.1, w239072 a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra A K := φ.toAlgebra
  have : IsScalarTower A K Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).2
    (fun a b h => Subtype.ext (congrArg Subtype.val h :))
  have : IsFractionRing A K := IsFractionRing.of_field A K (fun z => by
    obtain ⟨r, hr, q, hq, hz⟩ := w157548 z.1 z.2
    refine ⟨⟨r, hr⟩, ⟨q, hq⟩, Subtype.ext ?_⟩
    simp only [IntermediateField.coe_div]
    exact hz)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have w858620 : IsIntegral K t := ht.tower_top
  let L := IntermediateField.adjoin K {t}
  have : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional w858620
  let _ : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower A L Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsSeparable K L := inferInstance
  let f : L →ₐ[A] Ω := IsScalarTower.toAlgHom A L Ω
  have hf : Function.Injective f := Subtype.val_injective
  let x : L := IntermediateField.AdjoinSimple.gen K t
  have hfx : f x = t := rfl
  have hx : Algebra.adjoin K {x} = ⊤ := (IntermediateField.adjoin.powerBasis w858620).adjoin_gen_eq_top
  have hAx : IsIntegral A x := (isIntegral_algHom_iff f hf).1 ht
  let c' : L := ⟨c, hmem⟩
  have hfc : f c' = c := rfl
  have hc' : IsIntegral A c' := (isIntegral_algHom_iff f hf).1 hc
  have key := w597763 A K L x hx hAx c' hc'
  rw [Algebra.adjoin_singleton_eq_range_aeval] at key
  obtain ⟨q, hq⟩ := key
  change Polynomial.aeval x q = _ at hq
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨q, ?_⟩
  change Polynomial.aeval t q = _
  have h2 := congrArg f hq
  rw [map_mul, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, ← minpoly.algHom_eq f hf x,
    hfx, hfc] at h2
  exact h2

theorem w739518 (m : ℕ) (B : Type) [CommRing B] [Algebra k B] (f : MvPolynomial (Fin m) k ≃ₐ[k] B)
    (p : Polynomial (MvPolynomial (Fin m) k)) :
    Polynomial.mapAlgEquiv f p = p.map (f : MvPolynomial (Fin m) k →+* B) := by
  simp [Polynomial.mapAlgEquiv]
theorem w144841 (m : ℕ) (B : Type) [CommRing B] [Algebra k B] (f : MvPolynomial (Fin m) k ≃ₐ[k] B)
    (P : MvPolynomial (Option (Fin m)) k) :
    ((optionEquivLeft k (Fin m)).trans (Polynomial.mapAlgEquiv f)) (pderiv none P) =
      Polynomial.derivative (((optionEquivLeft k (Fin m)).trans (Polynomial.mapAlgEquiv f)) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, Polynomial.derivative_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p o hp =>
    rw [Derivation.leibniz, map_add, map_mul, Polynomial.derivative_mul, ← hp]
    rcases o with _ | i
    · simp [optionEquivLeft_X_none, pderiv_X, mul_comm, add_comm]
    · simp [optionEquivLeft_X_some, pderiv_X, mul_comm]
theorem w618868 (m : ℕ) (B : Type) [CommRing B] [Algebra k B] (f : MvPolynomial (Fin m) k ≃ₐ[k] B)
    (p : Polynomial B) (hp : p.Monic) :
    (optionEquivLeft k (Fin m) (((optionEquivLeft k (Fin m)).trans (Polynomial.mapAlgEquiv f)).symm p)).Monic := by
  rw [AlgEquiv.symm_trans_apply, AlgEquiv.apply_symm_apply]
  have : (Polynomial.mapAlgEquiv f).symm p = p.map (f.symm : B →+* MvPolynomial (Fin m) k) := by
    simp [Polynomial.mapAlgEquiv]
  rw [this]
  exact hp.map _
theorem w609132 (S : w593071 k) (y : S.ι → Ω) (u : Fin S.n → S.R)
    (hind : AlgebraicIndependent k (fun a => aeval y (u a))) (θ : S.R) (P : MvPolynomial (Option (Fin S.n)) k) :
    aeval y (aeval (fun o => Option.elim o θ u) P) =
      Polynomial.aeval (aeval y θ) (((optionEquivLeft k (Fin S.n)).trans (Polynomial.mapAlgEquiv hind.aevalEquiv)) P) := by
  have h : (aeval y).comp (aeval (fun o => Option.elim o θ u)) =
      ((Polynomial.aeval (aeval y θ)).restrictScalars k).comp
        ((optionEquivLeft k (Fin S.n)).trans (Polynomial.mapAlgEquiv hind.aevalEquiv)).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro o
    rcases o with _ | a
    · simp [optionEquivLeft_X_none]
    · have e1 : ((optionEquivLeft k (Fin S.n)).trans (Polynomial.mapAlgEquiv hind.aevalEquiv)) (X (some a)) =
          Polynomial.C (hind.aevalEquiv (X a)) := by
        rw [AlgEquiv.trans_apply, optionEquivLeft_X_some, w739518, Polynomial.map_C]
        rfl
      have e2 := hind.algebraMap_aevalEquiv (X a)
      rw [aeval_X] at e2
      simp only [AlgHom.comp_apply, aeval_X, Option.elim_some, AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom]
      rw [e1, Polynomial.aeval_C, e2]
  exact congrArg (fun g => g P) h
theorem w556685 [CharZero k] (S : w593071 k) {y : S.ι → Ω} (hy : S.v893965 y) (u : Fin S.n → S.R) (θ : S.R)
    (hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y (u a))) (y i))
    (hθ : adjoin k (Set.range fun a => aeval y (u a)) ⊔ k⟮aeval y θ⟯ = S.w397363 y) : ∃ Δ N, w289150 S.I u θ Δ N := by
  classical
  have hind := w360892 S y hy u hi
  set A' := Algebra.adjoin k (Set.range fun a => aeval y (u a)) with hA'
  have hic : IsIntegrallyClosed A' := IsIntegrallyClosed.of_equiv hind.aevalEquiv.toRingEquiv
  set e := (optionEquivLeft k (Fin S.n)).trans (Polynomial.mapAlgEquiv hind.aevalEquiv) with he
  set t := aeval y θ with w467053
  have hI : ∀ P : S.R, P ∈ S.I ↔ aeval y P = 0 := by
    intro P; rw [← hy]; exact RingHom.mem_ker
  have hint : ∀ P : S.R, IsIntegral A' (aeval y P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C, IsScalarTower.algebraMap_apply k A' Ω]
      exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (hi i)
  have ht : IsIntegral A' t := hint θ
  set m := minpoly A' t with hm
  have w049095 : e (e.symm m) = m := e.apply_symm_apply m
  refine ⟨aeval (fun o => Option.elim o θ u) (pderiv none (e.symm m)), (e.symm m).degreeOf none,
    ⟨⟨e.symm m, ?_, w618868 S.n A' hind.aevalEquiv m (minpoly.monic ht), rfl, ?_, by simp⟩, ?_, ?_, ?_⟩⟩
  · rw [← MulEquiv.irreducible_iff e, w049095]
    exact minpoly.irreducible ht
  · intro P
    rw [hI, w609132 S y u hind θ P, minpoly.isIntegrallyClosed_dvd_iff ht]
    have w672845 := map_dvd_iff e (a := e.symm m) (b := P)
    rw [w049095] at w672845
    exact w672845
  · have hΔ : aeval y (aeval (fun o => Option.elim o θ u) (pderiv none (e.symm m))) =
        Polynomial.aeval t (Polynomial.derivative m) := by
      rw [w609132 S y u hind θ, w144841 S.n A' hind.aevalEquiv, ← he, w049095]
    rw [hI, hΔ]
    intro h0
    have hdvd : m ∣ Polynomial.derivative m := minpoly.isIntegrallyClosed_dvd ht h0
    have hpos : 0 < m.natDegree := minpoly.natDegree_pos ht
    have hz : Polynomial.derivative m = 0 :=
      Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd (Polynomial.natDegree_derivative_lt hpos.ne')
    have : CharZero A' := charZero_of_injective_algebraMap (algebraMap k A').injective
    have := Polynomial.derivative_eq_zero.mp hz
    omega
  · intro i
    refine ⟨e.symm (minpoly A' (y i)), w618868 S.n A' hind.aevalEquiv _ (minpoly.monic (hi i)), ?_⟩
    rw [hI, w609132 S y u hind (X i), ← he, e.apply_symm_apply, aeval_X]
    exact minpoly.aeval _ _
  · intro i
    have hmem : y i ∈ IntermediateField.adjoin (IntermediateField.adjoin k (Set.range fun a => aeval y (u a))) {t} := by
      have h1 : y i ∈ S.w397363 y := IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
      rw [← hθ] at h1
      have h2 : IntermediateField.adjoin k (Set.range fun a => aeval y (u a)) ⊔ k⟮t⟯ ≤
          (IntermediateField.adjoin (IntermediateField.adjoin k (Set.range fun a => aeval y (u a))) {t}).restrictScalars k := by
        refine sup_le ?_ ?_
        · intro x hx
          exact (IntermediateField.adjoin (IntermediateField.adjoin k (Set.range fun a => aeval y (u a))) {t}).algebraMap_mem
            (⟨x, hx⟩ : IntermediateField.adjoin k (Set.range fun a => aeval y (u a)))
        · rw [IntermediateField.adjoin_simple_le_iff]
          exact IntermediateField.mem_adjoin_simple_self _ t
      exact h2 h1
    have hd := w073122 (Set.range fun a => aeval y (u a)) hic t (y i) ht (hi i) hmem
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hd
    obtain ⟨q, hq⟩ := hd
    refine ⟨e.symm q, ?_⟩
    rw [hI, map_sub, map_mul, aeval_X, w609132 S y u hind θ, w609132 S y u hind θ,
      w144841 S.n A' hind.aevalEquiv, ← he, w049095, e.apply_symm_apply]
    rw [sub_eq_zero]
    exact hq.symm
theorem w182567 {τ R : Type} [CommRing R] (w : τ → ℕ) (c : R) (P : MvPolynomial τ R)
    (m : τ →₀ ℕ) : (aeval (fun i => C (c ^ w i) * X i) P).coeff m = c ^ Finsupp.weight w m * P.coeff m := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial n a =>
    have w728137 : (n.prod fun i e => (C (c ^ w i) * X i : MvPolynomial τ R) ^ e) =
        C (c ^ Finsupp.weight w n) * monomial n 1 := by
      simp only [mul_pow, Finsupp.prod_mul, ← map_pow]
      rw [monomial_eq, C_1, one_mul, ← map_finsuppProd]
      congr 2
      rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_mul, smul_eq_mul, mul_comm]
    rw [aeval_monomial, w728137, coeff_monomial, algebraMap_eq, ← mul_assoc, ← map_mul, coeff_C_mul,
      coeff_monomial]
    split_ifs with h
    · subst h; ring
    · simp
  | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, hp, hq, mul_add]

theorem w104662 {τ R : Type} [CommRing R] (w : τ → ℕ) (c : R) (P : MvPolynomial τ R) (e : ℕ)
    (h : IsWeightedHomogeneous w P e) : aeval (fun i => C (c ^ w i) * X i) P = C (c ^ e) * P := by
  ext m
  rw [w182567, coeff_C_mul]
  by_cases hm : P.coeff m = 0
  · simp [hm]
  · rw [h hm]

theorem w262931 {τ R : Type} [Field R] [CharZero R] (w : τ → ℕ) (P : MvPolynomial τ R) (e : ℕ)
    (h : aeval (fun i => C ((2 : R) ^ w i) * X i) P = C (2 ^ e) * P) : IsWeightedHomogeneous w P e := by
  intro m hm
  have h1 := congrArg (fun Q : MvPolynomial τ R => Q.coeff m) h
  rw [w182567, coeff_C_mul] at h1
  have h2 : (2 : R) ^ Finsupp.weight w m = 2 ^ e := mul_right_cancel₀ hm h1
  have h3 : ((2 ^ Finsupp.weight w m : ℕ) : R) = ((2 ^ e : ℕ) : R) := by push_cast; exact h2
  exact Nat.pow_right_injective le_rfl (Nat.cast_injective h3)

theorem w698118 (S : w593071 k) {L : Type} [Field L] [Algebra k L] (l : ℕ) (P : S.R)
    (y : S.ι → L) : aeval y ((bind₁ S.F)^[l] P) = aeval (S.v987712^[l] y) P := by
  induction l generalizing P y with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply, ih, aeval_bind₁, Function.iterate_succ_apply']
    rfl

theorem w089198 (S : w911996 k) (l : ℕ) (P : S.R) (e : ℕ) (hP : P.IsHomogeneous e) :
    ((bind₁ S.F)^[l] P).IsHomogeneous (S.d ^ l * e) := by
  induction l generalizing P e with
  | zero => simpa using hP
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    have h1 : (bind₁ S.F P).IsHomogeneous (S.d * e) := hP.aeval S.F S.w169362
    have := ih _ _ h1
    rwa [pow_succ, mul_assoc]

theorem w215764 {L : Type} [Field L] [Algebra k L] (A : Subalgebra k L) (x : L) :
    IsIntegral A x ↔ ∀ O : ValuationSubring L, (∀ a ∈ A, a ∈ O) → x ∈ O := by
  have h := iInf_valuationSubring_superset (K := L) (s := (A : Set L))
  have hc : Subring.closure (A : Set L) = A.toSubring := Subring.closure_eq A.toSubring
  rw [hc] at h
  have h2 : x ∈ (integralClosure A.toSubring L).toSubring ↔ _ := Iff.of_eq (congrArg (x ∈ ·) h.symm)
  rw [Subring.mem_iInf] at h2
  constructor
  · intro hx O hO
    exact h2.mp hx ⟨O, fun a ha => hO a ha⟩
  · intro H
    exact h2.mpr fun V => H V.1 fun a ha => V.2 ha

theorem w181417 (S : w593071 k) {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (z : S.ι → L) (hz : S.w662836 z) (h : ∀ a, S.v987712 z (.inl a) ∈ O) : ∀ a, z (.inl a) ∈ O := by
  have hp := S.pole L z O hO hz
  have h1 : w874281 O (fun i => aeval z (S.F (.inl i))) ≤ 1 :=
    Finset.sup_le fun i _ => (O.valuation_le_one_iff _).mpr (h i)
  rw [max_eq_left h1] at hp
  have h2 : max 1 (w874281 O fun i => z (.inl i)) ≤ 1 := by
    have hle : max 1 (w874281 O fun i => z (.inl i)) ≤ max 1 (w874281 O fun i => z (.inl i)) ^ S.d :=
      le_self_pow (le_max_left _ _) (by have := S.two_le; omega)
    rw [← hp] at hle
    exact hle
  intro a
  rw [← O.valuation_le_one_iff]
  exact le_trans (Finset.le_sup (f := fun i => O.valuation (z (.inl i))) (Finset.mem_univ a))
    (le_trans (le_max_right _ _) h2)

theorem w011816 (S : w593071 k) {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (l : ℕ) : ∀ y : S.ι → L, S.w662836 y → (∀ a, (S.v987712^[l] y) (.inl a) ∈ O) → ∀ a, y (.inl a) ∈ O := by
  induction l with
  | zero => intro y _ h; exact h
  | succ l ih =>
    intro y hy h
    apply w181417 S O hO y hy
    apply ih (S.v987712 y) hy.v987712
    intro a
    rw [← Function.iterate_succ_apply]
    exact h a

theorem w769917 (S : w593071 k) {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hO : Over k O) (y : S.ι → L) (hy : S.w662836 y) (h : ∀ a, y (.inl a) ∈ O) (j : Fin S.M) : y (.inr j) ∈ O := by
  let A := Algebra.adjoin k (Set.range fun a => y (.inl a))
  have hint : IsIntegral A (y (.inr j)) := by
    obtain ⟨χ, hm, hχ⟩ := S.integral j
    let φ : MvPolynomial (Fin S.n) k →ₐ[k] A := aeval fun a => ⟨y (.inl a), Algebra.subset_adjoin ⟨a, rfl⟩⟩
    refine ⟨χ.map φ.toRingHom, hm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have key : (algebraMap A L).comp φ.toRingHom = (aeval (R := k) y).toRingHom.comp (rename Sum.inl).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [φ]
      · intro a; simp [φ]
    have hx : y (.inr j) = (aeval (R := k) y).toRingHom (X (.inr j)) := by simp
    rw [key, hx, ← Polynomial.hom_eval₂]
    exact RingHom.mem_ker.mp (hy hχ)
  let B : Subalgebra k L := { O.toSubring with algebraMap_mem' := hO }
  have hAB : A ≤ B := Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact h a)
  exact (w215764 A _).mp hint O fun a ha => hAB ha

theorem w277298 (S : w593071 k) {L : Type} [Field L] [Algebra k L] (l : ℕ) (y : S.ι → L) (hy : S.w662836 y)
    (O : ValuationSubring L) (hO : Over k O) (h : ∀ a, aeval y ((bind₁ S.F)^[l] (X (.inl a))) ∈ O) :
    ∀ i, y i ∈ O := by
  have h' : ∀ a, (S.v987712^[l] y) (.inl a) ∈ O := fun a => by
    have := h a
    rwa [w698118, aeval_X] at this
  have hl := w011816 S O hO l y hy h'
  rintro (a | j)
  · exact hl a
  · exact w769917 S O hO y hy hl j

theorem w663705 {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Algebra.IsSeparable F E] (C : Set F) (hC : C.Infinite) {ι : Type} (y : ι → E) (s : Finset ι) :
    ∃ c : ι → F, (∀ i, c i ∈ C) ∧ F⟮∑ i ∈ s, algebraMap F E (c i) * y i⟯ = adjoin F (y '' s) := by
  classical
  have : Finite (IntermediateField F E) :=
    Field.finite_intermediateField_of_exists_primitive_element F E (Field.exists_primitive_element F E)
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨c0, hc0⟩ := hC.nonempty
    exact ⟨fun _ => c0, fun _ => hc0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, w772902, hc⟩ := ih
    set γ := ∑ i ∈ s, algebraMap F E (c i) * y i with w228540
    let f : C → IntermediateField F E := fun x => F⟮γ + algebraMap F E (x : F) * y a⟯
    have : Infinite C := hC.to_subtype
    obtain ⟨x, x', w713276, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
    have w755455 : γ + algebraMap F E (x : F) * y a ∈ f x := mem_adjoin_simple_self F _
    have w248531 : γ + algebraMap F E (x' : F) * y a ∈ f x := by
      rw [heq]; exact mem_adjoin_simple_self F _
    have hya : y a ∈ f x := by
      have hsub := sub_mem w755455 w248531
      have e1 : (γ + algebraMap F E (x : F) * y a) - (γ + algebraMap F E (x' : F) * y a) =
          algebraMap F E ((x : F) - x') * y a := by rw [map_sub]; ring
      rw [e1] at hsub
      have hne' : ((x : F) - x') ≠ 0 := sub_ne_zero.mpr fun h => w713276 (Subtype.ext h)
      have := mul_mem ((f x).algebraMap_mem ((x : F) - x')⁻¹) hsub
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne', map_one, one_mul] at this
    have hγ : γ ∈ f x := by
      have := sub_mem w755455 (mul_mem ((f x).algebraMap_mem (x : F)) hya)
      simpa using this
    refine ⟨Function.update c a x, fun i => ?_, ?_⟩
    · by_cases h : i = a
      · subst h; simp [x.2]
      · simp [h, w772902 i]
    · rw [Finset.sum_insert ha, Function.update_self]
      have hs : ∑ i ∈ s, algebraMap F E (Function.update c a (x : F) i) * y i = γ :=
        Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
      rw [hs, add_comm]
      change f x = _
      apply le_antisymm
      · rw [adjoin_simple_le_iff]
        apply add_mem
        · have : γ ∈ adjoin F (y '' s) := hc ▸ mem_adjoin_simple_self F γ
          exact adjoin.mono F _ _ (Set.image_mono (by simp)) this
        · exact mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin F _ ⟨a, by simp, rfl⟩)
      · rw [adjoin_le_iff]
        rintro _ ⟨i, hi, rfl⟩
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hi) with rfl | hi
        · exact hya
        · have h1 : y i ∈ adjoin F (y '' s) := subset_adjoin F _ ⟨i, hi, rfl⟩
          rw [← hc] at h1
          exact (adjoin_simple_le_iff.mpr hγ) h1

theorem w358616 {R : Type} [Field R] [CharZero R] {n : ℕ} (w : Option (Fin n) → ℕ)
    (hw : w none = 1) (χ : MvPolynomial (Option (Fin n)) R) (N : ℕ) (hirr : Irreducible χ)
    (w295639 : (optionEquivLeft R (Fin n) χ).Monic) (w795580 : χ.degreeOf none = N)
    (hdvd : χ ∣ aeval (fun o => C ((2 : R) ^ w o) * X o) χ) : IsWeightedHomogeneous w χ N ∧ 0 < N := by
  classical
  set p := optionEquivLeft R (Fin n) χ with hp
  have w237598 : p.natDegree = N := by rw [hp, natDegree_optionEquivLeft, w795580]
  have w128625 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      rw [h] at w237598
      have hp1 := w295639.natDegree_eq_zero.mp w237598
      have h1 : χ = 1 := (optionEquivLeft R (Fin n)).injective (by rw [← hp, hp1, map_one])
      exact hirr.not_isUnit (h1 ▸ isUnit_one)
    · exact h
  set P := aeval (fun o => C ((2 : R) ^ w o) * X o) χ - C ((2 : R) ^ N) * χ with hP
  have w513159 : χ ∣ P := dvd_sub hdvd (dvd_mul_left _ _)
  have w639332 : ∀ m : Option (Fin n) →₀ ℕ, N ≤ m none → P.coeff m = 0 := by
    intro m hm
    have e1 : P.coeff m = (2 : R) ^ Finsupp.weight w m * χ.coeff m - 2 ^ N * χ.coeff m := by
      rw [hP, MvPolynomial.coeff_sub, w182567, coeff_C_mul]
    by_cases hc : χ.coeff m = 0
    · rw [e1, hc]; ring
    have hmem : m ∈ χ.support := mem_support_iff.mpr hc
    have hle := monomial_le_degreeOf none hmem
    have hmN : m none = N := le_antisymm (w795580 ▸ hle) hm
    have e2 : m = (Finsupp.some m).optionElim (m none) := by
      ext o; cases o <;> simp
    have hc' : (p.coeff (m none)).coeff (Finsupp.some m) ≠ 0 := by
      rw [hp, optionEquivLeft_coeff_coeff, ← e2]; exact hc
    rw [hmN, ← w237598, w295639.coeff_natDegree, coeff_one] at hc'
    have hs : 0 = Finsupp.some m := by
      by_contra h; simp [h] at hc'
    have hwt : Finsupp.weight w m = N := by
      rw [Finsupp.weight_eq_sum, Fintype.sum_option, hmN, hw]
      have : ∀ a : Fin n, m (some a) = 0 := fun a => by
        have := DFunLike.congr_fun hs a
        rw [Finsupp.some_apply] at this
        exact this.symm
      simp [this]
    rw [e1, hwt]; ring
  have hP0 : P = 0 := by
    by_contra w713276
    obtain ⟨g, hg⟩ := w513159
    have hg0 : g ≠ 0 := by rintro rfl; rw [mul_zero] at hg; exact w713276 hg
    have w730512 : optionEquivLeft R (Fin n) g ≠ 0 :=
      (map_ne_zero_iff _ (optionEquivLeft R (Fin n)).injective).mpr hg0
    have h1 : (optionEquivLeft R (Fin n) P).natDegree = N + (optionEquivLeft R (Fin n) g).natDegree := by
      rw [hg, map_mul, ← hp, w295639.natDegree_mul' w730512, w237598]
    have h2 : P.degreeOf none < N := (degreeOf_lt_iff w128625).mpr fun m hm => by
      by_contra h
      exact (mem_support_iff.mp hm) (w639332 m (not_lt.mp h))
    rw [natDegree_optionEquivLeft] at h1
    omega
  exact ⟨w262931 w χ N (sub_eq_zero.mp hP0), w128625⟩

theorem w196662 [CharZero k] (S : w911996 k) (l : ℕ) : ∃ θ Δ N e,
    w289150 S.I (fun a => (bind₁ S.F)^[l] (X (.inl a))) θ Δ N ∧ Δ.IsHomogeneous e := by
  classical
  obtain ⟨L, _, _, y, hy, htop⟩ := w593071.w211147 S.tow593071
  set u : Fin S.n → S.R := fun a => (bind₁ S.F)^[l] (X (.inl a)) with hu
  have w408410 : S.w662836 y := le_of_eq hy.symm
  have hO : ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → (∀ a, aeval y (u a) ∈ O) →
      ∀ i, y i ∈ O := fun O h1 h2 => w277298 S.tow593071 l y w408410 O h1 h2
  have hi : ∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => aeval y (u a))) (y i) := fun i =>
    (w215764 _ _).mpr fun O hA =>
      hO O (fun c => hA _ (Subalgebra.algebraMap_mem _ c)) (fun a => hA _ (Algebra.subset_adjoin ⟨a, rfl⟩)) i
  set K : IntermediateField k L := IntermediateField.adjoin k (Set.range fun a => aeval y (u a)) with hK
  have w838541 : ∀ i, IsIntegral K (y i) := fun i =>
    (w215764 K.toSubalgebra (y i)).mpr fun O hA =>
      hO O (fun c => hA _ (K.algebraMap_mem c)) (fun a => hA _ (IntermediateField.subset_adjoin k _ ⟨a, rfl⟩)) i
  have w387574 : IntermediateField.adjoin K (Set.range y) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin k (Set.range y) := by
      have h0 : S.w397363 y = ⊤ := htop
      rw [w593071.w397363] at h0
      rw [h0]
      trivial
    have hle : IntermediateField.adjoin k (Set.range y) ≤
        (IntermediateField.adjoin K (Set.range y)).restrictScalars k :=
      IntermediateField.adjoin_le_iff.mpr fun z hz => IntermediateField.subset_adjoin K _ hz
    exact hle hx
  have : FiniteDimensional K L := by
    have h0 := IntermediateField.finiteDimensional_adjoin (K := K) (S := Set.range y)
      (fun x ⟨i, hi'⟩ => hi' ▸ w838541 i)
    rw [w387574] at h0
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : Algebra.IsSeparable K L := inferInstance
  have : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
  obtain ⟨c, w772902, hc⟩ := w663705 (F := K) (E := L) (Set.range (algebraMap k K))
    (Set.infinite_range_of_injective (algebraMap k K).injective) y Finset.univ
  choose c0 hc0 using w772902
  set θ : S.R := ∑ i, C (c0 i) * X i with w606571
  have w382508 : aeval y θ = ∑ i, algebraMap K L (c i) * y i := by
    rw [w606571, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, aeval_X, ← hc0 i]
    rfl
  have hθ : IntermediateField.adjoin k (Set.range fun a => aeval y (u a)) ⊔ k⟮aeval y θ⟯ = S.w397363 y := by
    have h1 : K⟮aeval y θ⟯ = ⊤ := by rw [w382508, hc, Finset.coe_univ, Set.image_univ, w387574]
    have h2 := congrArg (IntermediateField.restrictScalars k) h1
    rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top,
      IntermediateField.adjoin_union, IntermediateField.adjoin_self] at h2
    rw [h2]
    exact htop.symm
  obtain ⟨Δ, N, hch⟩ := w556685 S.tow593071 hy u θ hi hθ
  obtain ⟨χ, hirr, w295639, w795580, w157548, hΔ⟩ := hch.out
  set ev : Option (Fin S.n) → S.R := fun o => Option.elim o θ u with w000881
  set Δ' := aeval ev (pderiv none χ) with w870431
  have w374706 : w289150 S.I u θ Δ' N := by
    refine ⟨⟨χ, hirr, w295639, w795580, w157548, by rw [sub_self]; exact S.I.zero_mem⟩, ?_, hch.int, ?_⟩
    · intro h
      apply hch.ne
      have h0 := S.I.add_mem hΔ h
      rwa [sub_add_cancel] at h0
    · intro i
      obtain ⟨Q, hQ⟩ := hch.w348245 i
      refine ⟨Q, ?_⟩
      have h0 := S.I.sub_mem hQ (S.I.mul_mem_right (X i) hΔ)
      convert h0 using 1
      ring
  set D := S.d ^ l with hD
  have w196146 : θ.IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  have w633118 : ∀ a, (u a).IsHomogeneous D := fun a => by
    simpa using w089198 S l (X (.inl a)) 1 (isHomogeneous_X _ _)
  let sc : S.ι → S.R := fun i => C ((2 : k) ^ (1 : S.ι → ℕ) i) * X i
  let w : Option (Fin S.n) → ℕ := fun o => Option.elim o 1 (fun _ => D)
  let sg : Option (Fin S.n) → MvPolynomial (Option (Fin S.n)) k := fun o => C ((2 : k) ^ w o) * X o
  have hcomm : ∀ Q : MvPolynomial (Option (Fin S.n)) k,
      aeval (R := k) sc (aeval (R := k) ev Q) = aeval (R := k) ev (aeval (R := k) sg Q) := by
    intro Q
    have h0 : (aeval (R := k) sc).comp (aeval (R := k) ev) = (aeval (R := k) ev).comp (aeval (R := k) sg) := by
      apply MvPolynomial.algHom_ext
      intro o
      simp only [AlgHom.comp_apply, aeval_X, sg, map_mul, aeval_C, algebraMap_eq]
      cases o with
      | none => exact w104662 1 2 θ 1 w196146
      | some a => exact w104662 1 2 (u a) D (w633118 a)
    exact DFunLike.congr_fun h0 Q
  have w939158 : ∀ P ∈ S.I, aeval sc P ∈ S.I := by
    intro P hP
    rw [← sum_homogeneousComponent P, map_sum]
    refine sum_mem fun j _ => ?_
    rw [w104662 1 2 _ j (homogeneousComponent_isHomogeneous j P)]
    exact Ideal.mul_mem_left _ _ (S.hom P hP j)
  have hdvd : χ ∣ aeval sg χ := by
    apply (w157548 _).mp
    have h0 := w939158 _ ((w157548 χ).mpr dvd_rfl)
    rw [hcomm] at h0
    exact h0
  obtain ⟨w030013, w128625⟩ := w358616 w rfl χ N hirr w295639 w795580 hdvd
  have w954294 : IsWeightedHomogeneous w (pderiv none χ) (N - 1) := by
    intro m hm
    rw [coeff_pderiv] at hm
    have h1 : χ.coeff (m + Finsupp.single none 1) ≠ 0 := left_ne_zero_of_mul hm
    have h2 := w030013 h1
    have hw1 : w none = 1 := rfl
    rw [map_add, Finsupp.weight_single, hw1, smul_eq_mul, mul_one] at h2
    omega
  have w361782 : aeval sg (pderiv none χ) = C ((2 : k) ^ (N - 1)) * pderiv none χ :=
    w104662 w 2 _ _ w954294
  refine ⟨θ, Δ', N, N - 1, w374706, ?_⟩
  apply w262931 1 Δ' (N - 1)
  show aeval (R := k) sc (aeval (R := k) ev (pderiv none χ)) = _
  rw [hcomm, w361782, map_mul, aeval_C, algebraMap_eq]
theorem w134673 [CharZero k] (S : w593071 k) {D} (h : S.v445937 D) : ∃ (u : Fin S.n → S.R) (θ Δ : S.R) (N : ℕ),
    w289150 S.I u θ Δ N ∧ Δ ∉ D := by
  classical
  obtain ⟨Ω, _, _, _, y, hy⟩ := w955610.D.v779970 S.prime
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  obtain ⟨O, hc⟩ := w955610.D.w219048 y h.1 (hy.le.trans h.2.1)
  obtain ⟨u, θ, hi, hu⟩ := w784427 S h hy hc
  have hm : ∀ P : S.R, aeval y P ∈ S.w397363 y := fun P =>
    w221077 (S.w397363 y).toSubring (fun i => subset_adjoin k _ ⟨i, rfl⟩) fun _ => (S.w397363 y).algebraMap_mem _
  obtain ⟨Δ, N, hΔ⟩ := w556685 S hy u θ hi (le_antisymm
    (sup_le (adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact hm _)) (adjoin_simple_le_iff.2 (hm _))) (adjoin_le_iff.2 (by
      rintro _ ⟨i, rfl⟩
      generalize hE : adjoin k (Set.range fun a => aeval y (u a)) ⊔ k⟮aeval y θ⟯ = E
      have h1 : ∀ a, aeval y (u a) ∈ E := fun a => (le_sup_left.trans hE.le) (subset_adjoin k _ ⟨a, rfl⟩)
      have h2 : aeval y θ ∈ E := (le_sup_right.trans hE.le) (mem_adjoin_simple_self k _)
      have h3 : IsAlgebraic E (y i) := IsAlgebraic.tower_top_of_subalgebra_le (B := E.toSubalgebra)
        (Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact h1 a)) (hi i).isAlgebraic
      obtain ⟨c, e⟩ := C.v062926 (y i) h3 fun τ => by
        have h4 : ∀ P : S.R, aeval y P ∈ E → aeval (τ ∘ y) P = aeval y P := fun P hP =>
          (w803503.v713420 (τ.restrictScalars k : Ω →ₐ[k] Ω) y P).trans (τ.commutes ⟨_, hP⟩)
        exact congrFun (hu (τ ∘ y) (hy.symm.trans (w807359 (τ.restrictScalars k : Ω →ₐ[k] Ω) y).symm).le
          (fun a => h4 _ (h1 a)) (by simp [h4 _ h2])) i
      exact e ▸ c.2)))
  refine ⟨u, θ, Δ, N, hΔ, fun hD => ?_⟩
  obtain ⟨χ, -, h1, -, h2, h3⟩ := hΔ.out
  have h4 : ∀ P, aeval y (aeval (fun o => Option.elim o θ u) P) =
      aeval (fun o => Option.elim o (aeval y θ) fun a => aeval y (u a)) P := fun P =>
    (comp_aeval_apply _ _ P).trans (by congr 2; ext (_ | a) <;> rfl)
  have h5 := h1.map (aeval fun a => aeval y (u a) : _ →ₐ[k] Ω).toRingHom
  have w911673 : aeval y Δ = _ := (sub_eq_zero.1 ((map_sub _ _ _).symm.trans (hy.ge h3))).trans ((h4 _).trans
    ((w940072 _ _ χ).2.trans ((IsAlgClosed.splits _).eval_root_derivative h5 ((Polynomial.mem_roots h5.ne_zero).2
      ((w940072 _ _ χ).1.symm.trans ((h4 χ).symm.trans (hy.ge ((h2 χ).2 dvd_rfl))))))))
  have h7 := (hc.2.2 Δ).1 hD
  rw [w911673, map_multiset_prod] at h7
  refine h7.not_ge (Multiset.one_le_prod_of_one_le fun b hb => ?_)
  obtain ⟨_, hb', rfl⟩ := Multiset.mem_map.1 hb
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hb'
  refine not_lt.1 fun hlt => hΔ.ne (hy.le (w911673.trans (Multiset.prod_eq_zero ?_)))
  suffices aeval y θ - r = 0 from this ▸ hb'
  have w376869 := (w940072 _ r χ).1.trans (Polynomial.isRoot_of_mem_roots (Multiset.mem_of_mem_erase hr))
  obtain ⟨ξ, hξ⟩ := w161984 (k := k) (y := fun o => Option.elim o (aeval y θ) fun a => aeval y (u a))
    (z := fun o => Option.elim o r fun a => aeval y (u a)) fun P hP => by
      obtain ⟨Q, rfl⟩ := (h2 P).1 (hy.le ((h4 P).trans hP))
      exact (map_mul _ _ _).trans (mul_eq_zero_of_left w376869 _)
  obtain ⟨O₁, hO, φ, w004267, -⟩ := w593874 _ ξ
  have w754179 : ∀ (a : Ω) (P : MvPolynomial (Option (Fin S.n)) k), aeval (fun o => Option.elim o (aeval y θ) fun a => aeval y (u a)) P = a → ∃ h : a ∈ O₁,
      φ ⟨a, h⟩ = aeval (fun o => Option.elim o r fun a => aeval y (u a)) P := by
    rintro _ P rfl
    exact ⟨hO ⟨P, rfl⟩, (w004267 ⟨_, P, rfl⟩).trans (hξ P)⟩
  have w206190 : ∀ i, y i ∈ O₁ := fun i => w010482 O₁ _
    (w803503.w713358 (fun c => (w754179 _ _ (aeval_C _ c)).1) fun a => (w754179 _ _ (aeval_X _ (some a))).1) (w879741 _ (hi i))
  have h12 : ∀ (P : S.R) (Q : MvPolynomial (Option (Fin S.n)) k), aeval (fun o => Option.elim o (aeval y θ) fun a => aeval y (u a)) Q = aeval y P →
      aeval (fun i => φ ⟨y i, w206190 i⟩) P = aeval (fun o => Option.elim o r fun a => aeval y (u a)) Q := fun P Q e => by
    obtain ⟨c, e'⟩ := w149726 (O₁.subtype.prod φ).range (y := y) (fun i => ⟨⟨y i, w206190 i⟩, rfl⟩) (P := P) fun α =>
      ⟨⟨_, (w754179 _ _ (aeval_C _ (P.coeff α))).1⟩, Prod.ext rfl ((w754179 _ _ (aeval_C _ (P.coeff α))).2.trans (aeval_C _ _))⟩
    exact (congrArg Prod.snd e').symm.trans ((congrArg φ (Subtype.ext (congrArg Prod.fst e'))).trans (w754179 _ _ e).2)
  have h13 : aeval (fun i => φ ⟨y i, w206190 i⟩) θ = r := (h12 θ _ (aeval_X _ none)).trans (aeval_X _ none)
  rw [← h13, hu _ (fun P hP => (h12 P 0 ((map_zero _).trans (hy.ge hP).symm)).trans (map_zero _))
    (fun a => (h12 _ _ (aeval_X _ (some a))).trans (aeval_X _ _)) (by rwa [h13]), sub_self]
theorem w983076 {R₁ R₂ L : Type} [CommRing R₁] [CommRing R₂] [CommRing L] [Algebra R₁ L]
    [Algebra R₂ L] (φ : R₁ →+* R₂) (hφ : ∀ r, algebraMap R₂ L (φ r) = algebraMap R₁ L r) {x : L}
    (hx : IsIntegral R₁ x) : IsIntegral R₂ x := by
  obtain ⟨p, hm, hp⟩ := hx
  refine ⟨p.map φ, hm.map φ, ?_⟩
  rw [Polynomial.eval₂_map]
  have : (algebraMap R₂ L).comp φ = algebraMap R₁ L := RingHom.ext hφ
  rw [this]; exact hp

theorem w306898 (S : w593071 k) (L : Type) [CommRing L] [Algebra k L] (z : S.ι → L)
    (hz : ∀ P ∈ S.I, aeval z P = 0) (P : S.R) :
    IsIntegral (Algebra.adjoin k (Set.range fun i => z (Sum.inl i))) (aeval z P) := by
  set C := Algebra.adjoin k (Set.range fun i => z (Sum.inl i)) with hC
  have hgen : ∀ i, IsIntegral C (z i) := by
    intro i
    rcases i with i | j
    · exact isIntegral_algebraMap (R := C) (A := L) (x := ⟨z (Sum.inl i), Algebra.subset_adjoin ⟨i, rfl⟩⟩)
    · obtain ⟨χ, hm, hχ⟩ := S.integral j
      let φ : MvPolynomial (Fin S.n) k →+* C :=
        (aeval fun i => (⟨z (Sum.inl i), Algebra.subset_adjoin ⟨i, rfl⟩⟩ : C)).toRingHom
      refine ⟨χ.map φ, hm.map φ, ?_⟩
      rw [Polynomial.eval₂_map]
      have hc : (algebraMap C L).comp φ = (aeval (R := k) z).toRingHom.comp
          (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [φ]
        · intro i; simp [φ]
      have hx : z (Sum.inr j) = (aeval (R := k) z).toRingHom (X (Sum.inr j)) := by simp
      rw [hc, hx, ← Polynomial.hom_eval₂]
      exact hz _ hχ
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, IsScalarTower.algebraMap_apply k C L]; exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact hp.mul (hgen i)


theorem w189668 {K : Type} [Field K] [Algebra k K] (v : w877358 k K) {σ : Type} (s : σ → K)
    (hs : ∀ i, s i ∈ w770264 v) (P : MvPolynomial σ k) : aeval s P ∈ w770264 v := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using w509576 v a
  | add p q hp hq => simpa using (w770264 v).add_mem _ _ hp hq
  | mul_X p i hp => simpa using (w770264 v).mul_mem _ _ hp (hs i)

theorem w706523 {K : Type} [Field K] [Algebra k K] (v : w877358 k K) (x : K) (hx : x ∈ w770264 v) :
    v040221 v x = IsLocalRing.residue (w770264 v) ⟨x, hx⟩ := by
  simp [v040221, hx]

theorem w680085 {K : Type} [Field K] [Algebra k K] (v : w877358 k K) {σ : Type} (s : σ → K)
    (hs : ∀ i, s i ∈ w770264 v) (P : MvPolynomial σ k) :
    aeval (fun i => v040221 v (s i)) P = v040221 v (aeval s P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, w706523 v _ (w509576 v a)]
    rfl
  | add p q hp hq =>
    have hmp := w189668 v s hs p
    have w125084 := w189668 v s hs q
    rw [map_add, map_add, hp, hq, w706523 v _ hmp, w706523 v _ w125084,
      w706523 v _ ((w770264 v).add_mem _ _ hmp w125084), ← map_add]
    rfl
  | mul_X p i hp =>
    have hmp := w189668 v s hs p
    rw [map_mul, map_mul, hp, aeval_X, aeval_X, w706523 v _ hmp,
      w706523 v _ (hs i),
      w706523 v _ ((w770264 v).mul_mem _ _ hmp (hs i)), ← map_mul]
    rfl


theorem w055807 {K : Type} [Field K] [Algebra k K] (v : w877358 k K) (x : K) :
    (w770264 v).valuation x < 1 ↔ v.val x < 1 :=
  ((Valuation.isEquiv_valuation_valuationSubring v.val).lt_one_iff_lt_one).symm

theorem w103223 {K : Type} [Field K] [Algebra k K] (v : w877358 k K) (x : w770264 v)
    (h : IsLocalRing.residue (w770264 v) x ≠ 0) : v.val (x : K) = 1 := by
  have hx : v.val (x : K) ≤ 1 := x.2
  refine le_antisymm hx (not_lt.1 fun hlt => h ?_)
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, rfl⟩
  have h1 : ((u : w770264 v) : K) * ((u⁻¹ : (w770264 v)ˣ) : w770264 v) = 1 := by
    rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]; rfl
  have h2 : v.val (((u⁻¹ : (w770264 v)ˣ) : w770264 v) : K) ≤ 1 := ((u⁻¹ : (w770264 v)ˣ) : w770264 v).2
  have h3 := congrArg v.val h1
  rw [map_mul, map_one] at h3
  have : v.val ((u : w770264 v) : K) * v.val (((u⁻¹ : (w770264 v)ˣ) : w770264 v) : K) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h2) hlt
  rw [h3] at this
  exact lt_irrefl _ this

theorem w925066 {K : Type} [Field K] [Algebra k K] (v : w877358 k K) {ι : Type} (x : ι → w770264 v)
    (hx : AlgebraicIndependent k fun i => IsLocalRing.residue (w770264 v) (x i)) :
    AlgebraicIndependent k fun o : Option ι => o.elim v.w405995 fun i => (x i : K) := by
  let φ : MvPolynomial ι k →+* w770264 v := eval₂Hom ((algebraMap k K).codRestrict (w770264 v) (w509576 v)) x
  have hA : ∀ Q : MvPolynomial ι k, ((φ Q : w770264 v) : K) = aeval (fun i => (x i : K)) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => rw [map_add, map_add, ← hp, ← hq]; rfl
    | mul_X p i hp =>
      rw [map_mul, map_mul, ← hp, aeval_X]
      exact congrArg₂ (· * ·) rfl (by simp [φ])
  have hB : ∀ Q : MvPolynomial ι k, IsLocalRing.residue (w770264 v) (φ Q) =
      aeval (fun i => IsLocalRing.residue (w770264 v) (x i)) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp only [φ, coe_eval₂Hom, eval₂_C, aeval_C]; rfl
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, φ, eval₂Hom_X', aeval_X]
  have hC : ∀ y ∈ Algebra.adjoin k (Set.range fun i => (x i : K)), v.val y ≤ 1 ∧ (y ≠ 0 → v.val y = 1) := by
    intro y hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hy
    obtain ⟨Q, rfl⟩ := hy
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← hA Q]
    refine ⟨(φ Q).2, fun w713276 => w103223 v _ fun h0 => w713276 ?_⟩
    rw [hB] at h0
    rw [algebraicIndependent_iff.1 hx Q h0, map_zero]; rfl
  refine AlgebraicIndependent.option_iff.2 ⟨algebraicIndependent_iff.2 fun Q hQ => ?_, ?_⟩
  · apply algebraicIndependent_iff.1 hx Q
    rw [← hB, ← hA] at *
    have : φ Q = 0 := Subtype.ext hQ
    rw [this, map_zero]
  rw [transcendental_iff]
  have hu : v.val v.w405995 < 1 := by
    rw [v.w275531, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hD : ∀ p : Polynomial (Algebra.adjoin k (Set.range fun i => (x i : K))),
      v.val (Polynomial.aeval v.w405995 p) ≤ 1 := by
    intro p
    rw [Polynomial.aeval_eq_sum_range]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, map_pow]
    exact mul_le_one' (hC _ (p.coeff i).2).1 (pow_le_one' hu.le _)
  have key : ∀ n, ∀ p : Polynomial (Algebra.adjoin k (Set.range fun i => (x i : K))),
      p.natDegree = n → Polynomial.aeval v.w405995 p = 0 → p = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro p hn hp
    by_contra w713276
    have e := Polynomial.divX_mul_X_add p
    have hp' : Polynomial.aeval v.w405995 p =
        Polynomial.aeval v.w405995 p.divX * v.w405995 + ((p.coeff 0 : Algebra.adjoin k (Set.range fun i => (x i : K))) : K) := by
      conv_lhs => rw [← e]
      simp
    by_cases hc : p.coeff 0 = 0
    · have h0 : Polynomial.aeval v.w405995 p.divX = 0 := by
        rw [hp', hc] at hp
        simpa [v.w366030] using hp
      have w795580 : p.natDegree ≠ 0 := fun h =>
        w713276 (by rw [Polynomial.eq_C_of_natDegree_eq_zero h, hc, map_zero])
      have h2 := ih (p.natDegree - 1) (by omega) p.divX
        Polynomial.natDegree_divX_eq_natDegree_tsub_one h0
      apply w713276
      rw [← e, h2, hc]
      simp
    · have w183632 : ((p.coeff 0 : Algebra.adjoin k (Set.range fun i => (x i : K))) : K) ≠ 0 :=
        fun h => hc (by exact_mod_cast h)
      have h1 := (hC _ (p.coeff 0).2).2 w183632
      have hlt : v.val (Polynomial.aeval v.w405995 p.divX * v.w405995) <
          v.val ((p.coeff 0 : Algebra.adjoin k (Set.range fun i => (x i : K))) : K) := by
        rw [h1, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hD _)) hu
      have h3 := congrArg v.val hp
      rw [hp', add_comm, v.val.map_add_eq_of_lt_left hlt, h1, map_zero] at h3
      exact one_ne_zero h3
  exact fun p hp => key _ p rfl hp

theorem w940203 {K : Type} [Field K] [Algebra k K] (v : w877358 k K) : Algebra.trdeg k (v949032 v) + 1 ≤ Algebra.trdeg k K := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (v949032 v)
  have hsurj : ∀ r : v949032 v, ∃ y : w770264 v, IsLocalRing.residue (w770264 v) y = r :=
    IsLocalRing.residue_surjective
  choose x hx using hsurj
  have hi : AlgebraicIndependent k fun i : s => IsLocalRing.residue (w770264 v) (x i) := by
    have e : (fun i : s => IsLocalRing.residue (w770264 v) (x i)) = ((↑) : s → v949032 v) := funext fun i => hx i
    rw [e]; exact hs.1
  have h := (w925066 v (fun i : s => x i) hi).cardinalMk_le_trdeg
  rw [Cardinal.mk_option, hs.cardinalMk_eq_trdeg] at h
  exact h
theorem w585984 {K : Type} [Field K] [Algebra k K] (v : w877358 k K) (x : K) (hx : x ∈ w770264 v) :
    v040221 v x = 0 ↔ v.val x < 1 := by
  rw [w706523 v x hx, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact w055807 v x

open IntermediateField.algebraAdjoinAdjoin in
theorem w946391 {ι R : Type} [Field R] [Algebra k R] (f : ι → R) :
    Algebra.trdeg k (adjoin k (Set.range f)) =
      Algebra.trdeg k (MvPolynomial ι k ⧸ RingHom.ker (aeval f : MvPolynomial ι k →ₐ[k] R)) := by
  have h1 := trdeg_add_eq (A := adjoin k (Set.range f)) k (Algebra.adjoin k (Set.range f))
  rw [trdeg_eq_zero (R := Algebra.adjoin k (Set.range f)) (A := adjoin k (Set.range f)), add_zero] at h1
  rw [← h1, ((Ideal.quotientKerEquivRange (aeval f : MvPolynomial ι k →ₐ[k] R)).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval k f).symm)).trdeg_eq]

theorem w121930 (S : w593071 k) [S.I.IsPrime] : Algebra.trdeg k (S.R ⧸ S.I) = S.n := by
  set z : S.ι → S.R ⧸ S.I := fun i => Ideal.Quotient.mk S.I (X i) with hz
  have w000881 : ∀ P : S.R, aeval z P = Ideal.Quotient.mk S.I P := by
    intro P
    have : (aeval z : S.R →ₐ[k] S.R ⧸ S.I) = Ideal.Quotient.mkₐ k S.I := by
      apply MvPolynomial.algHom_ext; intro i; simp [z]
    rw [this]; rfl
  have hind : AlgebraicIndependent k fun i : Fin S.n => z (Sum.inl i) := by
    rw [algebraicIndependent_iff]
    intro P hP
    apply S.indep
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← w000881, aeval_rename]
    exact hP
  have hint : Algebra.IsIntegral (Algebra.adjoin k (Set.range fun i => z (Sum.inl i))) (S.R ⧸ S.I) := by
    constructor
    intro x
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← w000881]
    exact w306898 S _ z (fun P hP => by rw [w000881]; exact Ideal.Quotient.eq_zero_iff_mem.2 hP) P
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun i => z (Sum.inl i))) (S.R ⧸ S.I) :=
    Algebra.IsIntegral.isAlgebraic
  apply le_antisymm
  · calc Algebra.trdeg k (S.R ⧸ S.I) ≤ Cardinal.mk (Set.range fun i : Fin S.n => z (Sum.inl i)) :=
        Algebra.IsAlgebraic.trdeg_le_cardinalMk k _
      _ ≤ Cardinal.mk (Fin S.n) := Cardinal.mk_range_le
      _ = S.n := Cardinal.mk_fin _
  · have := hind.cardinalMk_le_trdeg
    simpa using this

theorem w703515 (S : w593071 k) [S.I.IsPrime] :
    Algebra.trdeg k (FractionRing (S.R ⧸ S.I)) = S.n := by
  have : Algebra.IsAlgebraic (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  have : FaithfulSMul k (S.R ⧸ S.I) :=
    (faithfulSMul_iff_algebraMap_injective k _).mpr (algebraMap k _).injective
  have : FaithfulSMul (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective _ _)
  have h := trdeg_add_eq (A := FractionRing (S.R ⧸ S.I)) k (S.R ⧸ S.I)
  rw [trdeg_eq_zero (R := S.R ⧸ S.I) (A := FractionRing (S.R ⧸ S.I)), add_zero, w121930] at h
  exact h.symm

theorem w305963 {K : Type} [Field K] [Algebra k K] (v : w877358 k K) (B : Subalgebra k K)
    (hB : ∀ b ∈ B, v.w961495 b 0) (x : K) (hx : IsIntegral B x) : v.w961495 x 0 := by
  have hle : ∀ b ∈ B, b ∈ v.val.integer := fun b hb => v.w000389.1 (hB b hb)
  let φ : B →+* v.val.integer :=
    { toFun := fun b => ⟨b, hle b b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hx' : IsIntegral v.val.integer x := w983076 φ (fun _ => rfl) hx
  exact v.w000389.2 ((Valuation.integer.integers v.val).mem_of_integral hx')

theorem w622023 (S : w593071 k) [S.I.IsPrime] (P : S.R) :
    aeval (fun i => algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X i))) P =
      algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I P) := by
  have : (aeval (fun i => algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X i))) :
      S.R →ₐ[k] FractionRing (S.R ⧸ S.I)) =
      (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).comp (Ideal.Quotient.mkₐ k S.I) := by
    apply MvPolynomial.algHom_ext; intro i; simp
  rw [this]; rfl

theorem w271701 (S : w593071 k) [S.I.IsPrime] :
    FiniteDimensional (adjoin k (Set.range fun i : Fin S.n =>
      algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X (Sum.inl i)))))
      (FractionRing (S.R ⧸ S.I)) := by
  set K := FractionRing (S.R ⧸ S.I)
  set y : S.ι → K := fun i => algebraMap (S.R ⧸ S.I) K (Ideal.Quotient.mk S.I (X i)) with hy
  have w000881 : ∀ P : S.R, aeval y P = algebraMap (S.R ⧸ S.I) K (Ideal.Quotient.mk S.I P) :=
    w622023 S
  set E := adjoin k (Set.range fun i : Fin S.n => y (Sum.inl i)) with hE
  have hint : ∀ i, IsIntegral E (y i) := by
    intro i
    have h0 := w306898 S K y
      (fun P hP => by rw [w000881, Ideal.Quotient.eq_zero_iff_mem.2 hP, map_zero]) (X i)
    rw [aeval_X] at h0
    have hle : ∀ b ∈ Algebra.adjoin k (Set.range fun i : Fin S.n => y (Sum.inl i)), b ∈ E := fun b hb =>
      algebra_adjoin_le_adjoin k _ hb
    let φ : Algebra.adjoin k (Set.range fun i : Fin S.n => y (Sum.inl i)) →+* E :=
      { toFun := fun b => ⟨b, hle b b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact w983076 φ (fun _ => rfl) h0
  have hmem : ∀ P : S.R, aeval y P ∈ adjoin E (Set.range y) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C, IsScalarTower.algebraMap_apply k E K]
      exact IntermediateField.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have htop : adjoin E (Set.range y) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := S.R ⧸ S.I) x
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← w000881, ← w000881]
    exact div_mem (hmem P) (hmem Q)
  have hfd : FiniteDimensional E (adjoin E (Set.range y)) :=
    IntermediateField.finiteDimensional_adjoin (fun x hx => by obtain ⟨i, rfl⟩ := hx; exact hint i)
  rw [htop] at hfd
  exact (IntermediateField.topEquiv (F := E) (E := K)).toLinearEquiv.finiteDimensional

theorem w040083 (S : w593071 k) {f g : S.R} (h : ∀ D, S.v445937 D → f ∈ D → g ∉ D) (a r : S.R)
    (K : Type) [Field K] [Algebra k K] (y : S.ι → K) (hI : ∀ P ∈ S.I, aeval y P = 0)
    (w592256 : Algebra.trdeg k K = S.n) (hr : g * a - r * f ∈ S.I) (w029106 : aeval y f ≠ 0) (v : w877358 k K)
    (w573381 : w764325 (fun i => y (Sum.inl i)) v) : v.w961495 (aeval y a / aeval y f) 0 := by
  have hyv : ∀ i, v.w961495 (y i) 0 := by
    intro i
    have h0 := w306898 S K y hI (X i)
    rw [aeval_X] at h0
    refine w305963 v _ (fun b hb => ?_) _ h0
    rw [Algebra.adjoin_range_eq_range_aeval] at hb
    obtain ⟨Q, rfl⟩ := hb
    exact w877358.w961495.aeval (fun j => w573381.1 j) Q
  have w883883 : ∀ P : S.R, v.w961495 (aeval y P) 0 := fun P => w877358.w961495.aeval hyv P
  have hmem : ∀ i, y i ∈ w770264 v := fun i =>
    (Valuation.mem_valuationSubring_iff _ _).2 (v.w000389.1 (hyv i))
  have hP : ∀ P, aeval y P ∈ w770264 v := w189668 v y hmem
  set z : S.ι → v949032 v := fun i => v040221 v (y i) with hz
  set D := RingHom.ker (aeval z : S.R →ₐ[k] v949032 v) with w134855
  have hD : ∀ P, P ∈ D ↔ v.val (aeval y P) < 1 := by
    intro P
    rw [RingHom.mem_ker]
    have := w680085 v y hmem P
    rw [← w585984 v _ (hP P), ← this]
  have hDiv : S.v445937 D := by
    refine ⟨RingHom.ker_isPrime _, fun P w903072 => (hD P).2 ?_, ?_⟩
    · rw [hI P w903072, map_zero]; exact zero_lt_one
    have w974735 : Algebra.trdeg k (S.R ⧸ D) ≤ Algebra.trdeg k (v949032 v) :=
      trdeg_le_of_injective (Ideal.kerLiftAlg (aeval z : S.R →ₐ[k] v949032 v)) (Ideal.kerLiftAlg_injective _)
    have hres := w940203 v
    have hT := w573381.2
    have hQ : D.comap (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R) =
        RingHom.ker (aeval (fun i => v040221 v (y (Sum.inl i))) : MvPolynomial (Fin S.n) k →ₐ[k] v949032 v) := by
      ext P
      rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
      rfl
    have w800715 : v159054 k (Set.range fun i => v040221 v (y (Sum.inl i))) ≤ Algebra.trdeg k (S.R ⧸ D) := by
      unfold v159054
      rw [w946391, ← hQ]
      exact trdeg_le_of_injective (Ideal.quotientMapₐ D (rename Sum.inl) le_rfl)
        (Ideal.quotientMap_injective' (H := le_rfl) le_rfl)
    rw [← w592256]
    apply le_antisymm
    · exact (add_le_add w974735 le_rfl).trans hres
    · rw [← hT]; exact add_le_add w800715 le_rfl
  have hrel : aeval y g * aeval y a = aeval y r * aeval y f := by
    have := hI _ hr
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
    exact this
  rw [v.w000389]
  by_cases hlt : v.val (aeval y f) < 1
  · have w162464 : f ∈ D := (hD f).2 hlt
    have hg : ¬ v.val (aeval y g) < 1 := fun hh => h D hDiv w162464 ((hD g).2 hh)
    have hg1 : v.val (aeval y g) = 1 := le_antisymm (v.w000389.1 (w883883 g)) (not_lt.1 hg)
    have hg0 : aeval y g ≠ 0 := by
      intro h0; rw [h0, map_zero] at hg1; exact zero_ne_one hg1
    have he : aeval y a / aeval y f = aeval y r / aeval y g := by
      rw [div_eq_div_iff w029106 hg0]; linear_combination hrel
    rw [he, map_div₀, hg1, div_one]
    exact v.w000389.1 (w883883 r)
  · have hf1 : v.val (aeval y f) = 1 := le_antisymm (v.w000389.1 (w883883 f)) (not_lt.1 hlt)
    rw [map_div₀, hf1, div_one]
    exact v.w000389.1 (w883883 a)
theorem w210511 (S : w593071 k) {f g : S.R} (hf : f ∉ S.I) (h : ∀ D, S.v445937 D → f ∈ D → g ∉ D) (a : S.R)
    (ha : g * a ∈ S.I ⊔ Ideal.span {f}) : a ∈ S.I ⊔ Ideal.span {f} := by
  have : S.I.IsPrime := S.prime
  obtain ⟨i₀, hi₀, z₀, hz₀, hsum⟩ := Submodule.mem_sup.1 ha
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hz₀
  have hr : g * a - r * f ∈ S.I := by rw [← hsum]; simpa using hi₀
  have w000881 := w622023 S
  have w579418 : ∀ P, aeval (fun i => algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))
      (Ideal.Quotient.mk S.I (X i))) P = 0 ↔ P ∈ S.I := by
    intro P
    rw [w000881, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  have hfd := w271701 S
  have w029106 := fun h0 => hf ((w579418 f).1 h0)
  have hc := w084222 (k := k) (fun i : Fin S.n => algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))
      (Ideal.Quotient.mk S.I (X (Sum.inl i)))) (fun v w573381 => w040083 S h a r _ _
      (fun P hP => (w579418 P).2 hP) (w703515 S) hr w029106 v w573381)
  let e := AlgEquiv.ofInjective (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)))
    (IsFractionRing.injective _ _)
  have hle : ∀ b ∈ Algebra.adjoin k (Set.range fun i : Fin S.n => algebraMap (S.R ⧸ S.I)
      (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X (Sum.inl i)))),
      b ∈ (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).range := by
    intro b hb
    refine Algebra.adjoin_le ?_ hb
    rintro _ ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  let φ : Algebra.adjoin k (Set.range fun i : Fin S.n => algebraMap (S.R ⧸ S.I)
      (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I (X (Sum.inl i)))) →+* S.R ⧸ S.I :=
    e.symm.toRingHom.comp
      { toFun := fun b => ⟨b, hle b b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
        map_zero' := rfl, map_add' := fun _ _ => rfl }
  have key : ∀ w : (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).range,
      algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (e.symm w) = (w : FractionRing (S.R ⧸ S.I)) := by
    intro w
    have h2 : ((e (e.symm w)) : FractionRing (S.R ⧸ S.I)) =
        algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (e.symm w) := AlgEquiv.ofInjective_apply _ _ _
    rw [AlgEquiv.apply_symm_apply] at h2
    exact h2.symm
  have hφ : ∀ b, algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (φ b) = (b : FractionRing (S.R ⧸ S.I)) :=
    fun b => key ⟨b, hle b b.2⟩
  have w970366 := w983076 φ hφ hc
  have hn : IsIntegrallyClosed (S.R ⧸ S.I) := S.normal
  obtain ⟨q, hq⟩ := (IsIntegrallyClosed.isIntegral_iff (K := FractionRing (S.R ⧸ S.I))).1 w970366
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective q
  rw [← w000881, eq_div_iff w029106] at hq
  have hQ : a - Q * f ∈ S.I := by
    rw [← w579418, map_sub, map_mul, hq, sub_self]
  exact Submodule.mem_sup.2 ⟨a - Q * f, hQ, Q * f, Ideal.mem_span_singleton'.2 ⟨Q, rfl⟩, by ring⟩

theorem w795025 {K : Type} [Field K] [Algebra k K] {n : ℕ} (D : Derivation k K K) (s : Fin n → K)
    (P : MvPolynomial (Fin n) k) : D (aeval s P) = ∑ b, aeval s (pderiv b P) * D (s b) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.aeval_C]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, Derivation.leibniz, pderiv_X, Pi.single_apply,
      map_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    simp only [apply_ite (aeval s), map_one, map_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    apply Finset.sum_congr rfl; intros; ring

theorem w678400 {n : ℕ} (β : MvPolynomial (Fin n) k) (a : Fin n) (h : pderiv a β ≠ 0) :
    (pderiv a β).totalDegree + 1 ≤ β.totalDegree := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, m ∈ (pderiv a β).support := by
    by_contra hc; push Not at hc; exact h (by ext m; simpa using hc m)
  have key : ∀ m ∈ (pderiv a β).support, (m.sum fun _ e => e) + 1 ≤ β.totalDegree := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have h1 : m + Finsupp.single a 1 ∈ β.support := by
      rw [mem_support_iff]; intro h0; exact hm (by simp [h0])
    have := le_totalDegree h1
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at this
  have : (pderiv a β).totalDegree ≤ β.totalDegree - 1 :=
    Finset.sup_le fun m hm => by have := key m hm; omega
  have := key m hm
  omega

theorem w700901 {n : ℕ} {β : MvPolynomial (Fin n) k} (hβ : Irreducible β) (a : Fin n)
    (h : β ∣ pderiv a β) : pderiv a β = 0 := by
  by_contra h0
  obtain ⟨r, hr⟩ := h
  have hr0 : r ≠ 0 := by rintro rfl; exact h0 (by simp [hr])
  have h1 := w678400 β a h0
  rw [hr, totalDegree_mul_of_isDomain hβ.ne_zero hr0] at h1
  omega

theorem w089096 {n : ℕ} {β : MvPolynomial (Fin n) k} (h : ∀ a, pderiv a β = 0)
    (m : Fin n →₀ ℕ) (hm : m ∈ β.support) (i : Fin n) : ((m i : ℕ) : k) = 0 := by
  classical
  by_cases hi : m i = 0
  · simp [hi]
  have hm' : m = (m - Finsupp.single i 1) + Finsupp.single i 1 := by
    ext j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [Finsupp.single_apply, Ne.symm hj]
  have h2 := coeff_pderiv (i := i) β (m - Finsupp.single i 1)
  rw [h i, ← hm'] at h2
  have h2' : β.coeff m * (((m - Finsupp.single i 1 : Fin n →₀ ℕ) i : ℕ) + 1 : k) = 0 := by rw [← h2]; simp
  rw [mem_support_iff] at hm
  have h3 : ((m - Finsupp.single i 1 : Fin n →₀ ℕ) i : k) + 1 = 0 := by
    rcases mul_eq_zero.1 h2' with h4 | h4
    · exact absurd h4 hm
    · exact h4
  have h5 : (m - Finsupp.single i 1 : Fin n →₀ ℕ) i + 1 = m i := by simp; omega
  rw [← h5]; push_cast; exact h3

theorem w185823 {n : ℕ} {β : MvPolynomial (Fin n) k} (hβ : Irreducible β) : ∃ a, ¬ β ∣ pderiv a β := by
  classical
  by_contra hc
  push Not at hc
  have hz : ∀ a, pderiv a β = 0 := fun a => w700901 hβ a (hc a)
  have w354342 := w089096 hz
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | hp
  · set p := ringChar k with w218842
    have : Fact p.Prime := ⟨hp⟩
    have : CharP (MvPolynomial (Fin n) k) p :=
      charP_of_injective_algebraMap (MvPolynomial.C_injective (Fin n) k) p
    have hdvd : ∀ m ∈ β.support, ∀ i, p ∣ m i := fun m hm i =>
      (CharP.cast_eq_zero_iff k p _).1 (w354342 m hm i)
    let r : k → k := fun c => Classical.choose (IsAlgClosed.exists_pow_nat_eq c hp.pos)
    have hr : ∀ c, r c ^ p = c := fun c => Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq c hp.pos)
    let g : MvPolynomial (Fin n) k :=
      ∑ m ∈ β.support, monomial (Finsupp.mapRange (fun e => e / p) (by simp) m) (r (β.coeff m))
    have hg : g ^ p = β := by
      simp only [g]
      rw [sum_pow_char]
      conv_rhs => rw [← β.support_sum_monomial_coeff]
      apply Finset.sum_congr rfl
      intro m hm
      have w527694 : p • Finsupp.mapRange (fun e => e / p) (by simp) m = m := by
        ext i; simp [Nat.mul_div_cancel' (hdvd m hm i)]
      rw [monomial_pow, hr, w527694]
    have hp2 : 2 ≤ p := hp.two_le
    have hsplit : β = g * g ^ (p - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega), hg]
    rcases hβ.isUnit_or_isUnit hsplit with hu | hu
    · exact hβ.not_isUnit (hg ▸ hu.pow p)
    · have hu' : IsUnit g := (isUnit_pow_iff (by omega)).1 hu
      exact hβ.not_isUnit (hg ▸ hu'.pow p)
  · have : CharP k 0 := hp ▸ ringChar.charP k
    have hm0 : ∀ m ∈ β.support, m = 0 := by
      intro m hm; ext i
      exact Nat.eq_zero_of_zero_dvd ((CharP.cast_eq_zero_iff k 0 _).1 (w354342 m hm i))
    have hC : β = C (β.coeff 0) := by
      ext m
      rw [coeff_C]
      split_ifs with h0
      · rw [h0]
      · by_contra w713276
        exact h0 (hm0 m (mem_support_iff.2 w713276)).symm
    have hc0 : β.coeff 0 ≠ 0 := by
      intro h0; rw [h0, C_0] at hC; exact hβ.ne_zero hC
    exact hβ.not_isUnit (hC ▸ (isUnit_iff_ne_zero.2 hc0).map C)


theorem w871537 {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    {x : K} (hx : x ∈ adjoin k (Set.range s)) (hi : IsIntegral (Algebra.adjoin k (Set.range s)) x) :
    x ∈ Algebra.adjoin k (Set.range s) := by
  classical
  have hle : Algebra.adjoin k (Set.range s) ≤ (adjoin k (Set.range s)).toSubalgebra :=
    algebra_adjoin_le_adjoin k (Set.range s)
  let _ : Algebra (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) :=
    (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have _ : IsScalarTower (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : FaithfulSMul (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Subalgebra.inclusion_injective hle)
  have _ : IsFractionRing (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) := by
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    obtain ⟨r, q, hrq⟩ := (mem_adjoin_range_iff k s z).1 z.2
    refine ⟨hs.aevalEquiv r, hs.aevalEquiv q, ?_⟩
    apply Subtype.ext
    rw [hrq, IntermediateField.coe_div]
    simp only [RingHom.algebraMap_toAlgebra]
    change _ = ((hs.aevalEquiv r : K)) / ((hs.aevalEquiv q : K))
    rw [← hs.algebraMap_aevalEquiv r, ← hs.algebraMap_aevalEquiv q]
    rfl
  have _ : UniqueFactorizationMonoid (Algebra.adjoin k (Set.range s)) :=
    (hs.aevalEquiv.toMulEquiv).uniqueFactorizationMonoid inferInstance
  have hi' : IsIntegral (Algebra.adjoin k (Set.range s)) (⟨x, hx⟩ : adjoin k (Set.range s)) := by
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) K)
      (algebraMap (adjoin k (Set.range s)) K).injective]
    exact hi
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi'
  have h2 : (y : K) = x := congrArg Subtype.val hy
  rw [← h2]
  exact y.2

theorem w299093 {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} {v : w877358 k K}
    (hs0 : ∀ i, v.w961495 (s i) 0) (a : Algebra.adjoin k (Set.range s)) : v.w961495 (a : K) 0 := by
  obtain ⟨r, hr⟩ : (a : K) ∈ (MvPolynomial.aeval (R := k) s).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact a.2
  rw [← hr]
  exact w877358.w961495.aeval hs0 r

theorem w435774 {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} {v : w877358 k K}
    (hs0 : ∀ i, v.w961495 (s i) 0) {z : K} (hz : IsIntegral (Algebra.adjoin k (Set.range s)) z) : v.w961495 z 0 := by
  have hA : ∀ a : Algebra.adjoin k (Set.range s), v.val (a : K) ≤ 1 := fun a =>
    v.w000389.1 (w299093 hs0 a)
  let _ : Algebra (Algebra.adjoin k (Set.range s)) v.val.integer :=
    (RingHom.codRestrict (algebraMap (Algebra.adjoin k (Set.range s)) K) v.val.integer (fun a => hA a)).toAlgebra
  have _ : IsScalarTower (Algebra.adjoin k (Set.range s)) v.val.integer K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h1 : IsIntegral v.val.integer z := hz.tower_top
  have h2 := Valuation.Integers.mem_of_integral (Valuation.integer.integers v.val) h1
  exact v.w000389.2 h2

theorem w584877 {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} {v : w877358 k K}
    (hs0 : ∀ i, v.w961495 (s i) 0) (D : Derivation k K K) (hD : ∀ j, v.w961495 (D (s j)) 0) (a : Algebra.adjoin k (Set.range s)) :
    v.w961495 (D (a : K)) 0 := by
  obtain ⟨r, hr⟩ : (a : K) ∈ (MvPolynomial.aeval (R := k) s).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]; exact a.2
  have hr' : aeval s r = (a : K) := hr
  rw [← hr', w795025]
  apply w877358.w961495.v078602
  intro b _
  simpa using (w877358.w961495.aeval hs0 (pderiv b r)).mul (hD b)

theorem w158616 {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K] [Algebra.IsSeparable (adjoin k (Set.range s)) K] {v : w877358 k K}
    (w573381 : w764325 s v) (D : Derivation k K K) (hD : ∀ j, v.w961495 (D (s j)) 0) :
    ∃ c : ℕ, ∀ g, v.w961495 g 0 → v.w961495 (D g) (-c) := by
  classical
  have hle : Algebra.adjoin k (Set.range s) ≤ (adjoin k (Set.range s)).toSubalgebra :=
    algebra_adjoin_le_adjoin k (Set.range s)
  let _ : Algebra (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) :=
    (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have _ : IsScalarTower (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : FaithfulSMul (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Subalgebra.inclusion_injective hle)
  have _ : IsFractionRing (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) := by
    refine IsFractionRing.of_field _ _ (fun z => ?_)
    obtain ⟨r, q, hrq⟩ := (mem_adjoin_range_iff k s z).1 z.2
    refine ⟨hs.aevalEquiv r, hs.aevalEquiv q, ?_⟩
    apply Subtype.ext
    rw [hrq, IntermediateField.coe_div]
    simp only [RingHom.algebraMap_toAlgebra]
    change _ = ((hs.aevalEquiv r : K)) / ((hs.aevalEquiv q : K))
    rw [← hs.algebraMap_aevalEquiv r, ← hs.algebraMap_aevalEquiv q]
    rfl
  have _ : UniqueFactorizationMonoid (Algebra.adjoin k (Set.range s)) :=
    (hs.aevalEquiv.toMulEquiv).uniqueFactorizationMonoid inferInstance
  have _ : IsNoetherianRing (Algebra.adjoin k (Set.range s)) :=
    isNoetherianRing_of_ringEquiv _ hs.aevalEquiv.toRingEquiv
  have hfin : Module.Finite (Algebra.adjoin k (Set.range s)) (integralClosure (Algebra.adjoin k (Set.range s)) K) :=
    IsIntegralClosure.finite (Algebra.adjoin k (Set.range s)) (adjoin k (Set.range s)) K
      (integralClosure (Algebra.adjoin k (Set.range s)) K)
  obtain ⟨S, hS⟩ := hfin.fg_top
  let c : ℕ := ∑ z ∈ S, (-(v.v121985 (D (z : K)))).toNat
  have hz : ∀ z ∈ S, v.w961495 (D (z : K)) (-c) := by
    intro z w055033
    rw [w877358.w520643]
    by_cases h0 : D (z : K) = 0
    · exact Or.inl h0
    · right
      have h1 : (-(v.v121985 (D (z : K)))).toNat ≤ c :=
        Finset.single_le_sum (f := fun z : integralClosure (Algebra.adjoin k (Set.range s)) K =>
          (-(v.v121985 (D (z : K)))).toNat) (fun _ _ => Nat.zero_le _) w055033
      have h2 : -(v.v121985 (D (z : K))) ≤ ((-(v.v121985 (D (z : K)))).toNat : ℤ) := Int.self_le_toNat _
      omega
  have hint : ∀ b, IsIntegral (Algebra.adjoin k (Set.range s)) b → v.w961495 (D b) (-c) := by
    intro b hb
    have hmem : (⟨b, hb⟩ : integralClosure (Algebra.adjoin k (Set.range s)) K) ∈
        Submodule.span (Algebra.adjoin k (Set.range s)) (S : Set _) := by
      rw [hS]; exact Submodule.mem_top
    obtain ⟨f, -, hf⟩ := (Submodule.mem_span_finset).1 hmem
    have hb' : b = ∑ z ∈ S, ((f z : Algebra.adjoin k (Set.range s)) : K) * (z : K) := by
      have := congrArg Subtype.val hf
      calc b = ((⟨b, hb⟩ : integralClosure (Algebra.adjoin k (Set.range s)) K) : K) := rfl
        _ = _ := by rw [← this]; simp [Algebra.smul_def]
    rw [hb', map_sum]
    apply w877358.w961495.v078602
    intro z w055033
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    apply w877358.w961495.add
    · simpa using (w299093 w573381.1 (f z)).mul (hz z w055033)
    · have h3 := (w435774 w573381.1 z.2).mul (w584877 w573381.1 D hD (f z))
      exact h3.mono (by simp)
  refine ⟨c, fun g hg => ?_⟩
  obtain ⟨s', w559941, w709021, w145240⟩ := w160464 s w573381 hg
  have w782775 : s' ≠ 0 := by
    intro h0; rw [h0, map_zero] at w559941; exact zero_ne_one w559941
  have key : s' * D g = D (s' * g) - g * D s' := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  have w112245 : v.w961495 (s' * D g) (0 + -(c : ℤ)) := by
    rw [key, zero_add]
    apply w877358.w961495.v121055 (hint _ w145240)
    have := hg.mul (hint _ w709021)
    simpa using this
  refine w877358.w961495.v058612 w112245 ?_
  rw [zero_add, w877358.w263539, w559941]
  exact lt_irrefl 1

theorem w255612 {K : Type} [Field K] [Algebra k K] {F : IntermediateField k K} {e : ℕ}
    {v : w877358 k K} {v₀ : w877358 k F} (h : w070328 F.val v v₀ e) (x : F) : v.v121985 (x : K) = e * v₀.v121985 x := h.2 x

theorem w576348 {K : Type} [Field K] [Algebra k K] {F : IntermediateField k K} {e : ℕ}
    {v : w877358 k K} {v₀ : w877358 k F} (h : w070328 F.val v v₀ e) {x : F} (hx : v.w961495 (x : K) 0) : v₀.w961495 x 0 := by
  by_cases h0 : x = 0
  · simp [h0]
  have hx0 : (x : K) ≠ 0 := fun h' => h0 (Subtype.ext h')
  rw [v.v364476 hx0, w255612 h] at hx
  rw [v₀.v364476 h0]
  have he : (0 : ℤ) < e := by exact_mod_cast h.1
  nlinarith

theorem w371957 {K : Type} [Field K] [Algebra k K] {n : ℕ} (s : Fin n → K)
    (Q : MvPolynomial (Fin n) k) : aeval s Q ∈ adjoin k (Set.range s) := by
  have : aeval s Q ∈ Algebra.adjoin k (Set.range s) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨Q, rfl⟩
  exact IntermediateField.algebra_adjoin_le_adjoin k _ this

theorem w036443 {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K}
    (hs : AlgebraicIndependent k s) {x : adjoin k (Set.range s)}
    (hx : IsIntegral (Algebra.adjoin k (Set.range
      (fun i => (⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range s))))) x) :
    ∃ P : MvPolynomial (Fin n) k, aeval s P = x := by
  set t : Fin n → adjoin k (Set.range s) := fun i => ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ with ht
  have w428092 : (Algebra.adjoin k (Set.range t)).map (adjoin k (Set.range s)).val = Algebra.adjoin k (Set.range s) := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]; rfl
  have hmem : ∀ a : Algebra.adjoin k (Set.range t),
      ((adjoin k (Set.range s)).val.toRingHom.comp (algebraMap (Algebra.adjoin k (Set.range t)) (adjoin k (Set.range s)))) a ∈ Algebra.adjoin k (Set.range s) := by
    intro a; rw [← w428092]; exact Subalgebra.mem_map.2 ⟨a, a.2, rfl⟩
  have hi := IsIntegral.map_of_comp_eq (((adjoin k (Set.range s)).val.toRingHom.comp (algebraMap _ (adjoin k (Set.range s)))).codRestrict _ hmem)
    (adjoin k (Set.range s)).val.toRingHom (RingHom.ext fun a => rfl) hx
  have hx' := w871537 hs (x := (x : K)) x.2 hi
  rw [Algebra.adjoin_range_eq_range_aeval] at hx'
  obtain ⟨P, hP⟩ := hx'
  exact ⟨P, hP⟩

theorem w218373 {K : Type} [Field K] [Algebra k K] {n : ℕ} (s : Fin n → K) :
    adjoin k (Set.range (fun i => (⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range s)))) = ⊤ := by
  set t : Fin n → adjoin k (Set.range s) := fun i => ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ with ht
  have w428092 : (adjoin k (Set.range t)).map (adjoin k (Set.range s)).val = adjoin k (Set.range s) := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]; rfl
  rw [eq_top_iff]
  intro x _
  have hx : (x : K) ∈ (adjoin k (Set.range t)).map (adjoin k (Set.range s)).val := by rw [w428092]; exact x.2
  obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map _).1 hx
  have : y = x := Subtype.ext hyx
  rw [← this]; exact hy

theorem w385584 {K : Type} [Field K] [Algebra k K] {n : ℕ} (s : Fin n → K) :
    FiniteDimensional (adjoin k (Set.range (fun i => (⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range s)))))
      (adjoin k (Set.range s)) := by
  rw [w218373 (k := k) s]
  have : Module.Free (⊤ : IntermediateField k (adjoin k (Set.range s))) (adjoin k (Set.range s)) :=
    Module.Free.of_divisionRing _ _
  exact Module.finite_of_finrank_pos (by rw [IntermediateField.finrank_top]; norm_num)

theorem w962843 {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K}
    [FiniteDimensional (adjoin k (Set.range s)) K] {v : w877358 k K} (w573381 : w764325 s v)
    {v₀ : w877358 k (adjoin k (Set.range s))} (h : w070328 (adjoin k (Set.range s)).val v v₀ e) :
    w764325 (fun i => (⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ : adjoin k (Set.range s))) v₀ := by
  set t : Fin n → adjoin k (Set.range s) := fun i => ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ with ht
  refine ⟨fun i => w576348 h (w573381.1 i), ?_⟩
  obtain ⟨ψ, hψ⟩ := w802534 _ h
  have w592256 : v159054 k (Set.range fun i => v040221 v₀ (t i)) = v159054 k (Set.range fun i => v040221 v (s i)) := by
    unfold v159054
    have hr : (Set.range fun i => v040221 v (s i)) = ψ '' Set.range (fun i => v040221 v₀ (t i)) := by
      rw [← Set.range_comp]; congr 1; funext i; simp only [Function.comp_apply, hψ]; rfl
    rw [hr, ← IntermediateField.adjoin_map]
    exact (IntermediateField.equivMap _ ψ).trdeg_eq
  rw [w592256, w573381.2, ← trdeg_add_eq k (adjoin k (Set.range s)) (A := K), trdeg_eq_zero (R := adjoin k (Set.range s)) (A := K), add_zero]

theorem w191586 {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K] {v : w877358 k K} (w573381 : w764325 s v) {v₀ : w877358 k (adjoin k (Set.range s))}
    (h : w070328 (adjoin k (Set.range s)).val v v₀ e) {g : K} (hg : g ∈ adjoin k (Set.range s)) (hg0 : v.w961495 g 0) :
    ∃ P Q : MvPolynomial (Fin n) k, v.val (aeval s Q) = 1 ∧ g = aeval s P / aeval s Q := by
  set t : Fin n → adjoin k (Set.range s) := fun i => ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ with ht
  have hvt : w764325 t v₀ := w962843 w573381 h
  have : FiniteDimensional (adjoin k (Set.range t)) (adjoin k (Set.range s)) := w385584 (k := k) s
  have w229887 : v₀.w961495 ⟨g, hg⟩ 0 := w576348 h hg0
  obtain ⟨s', w559941, w709021, w145240⟩ := w160464 t hvt w229887
  obtain ⟨Q, hQ⟩ := w036443 hs w709021
  obtain ⟨P, hP⟩ := w036443 hs w145240
  have w782775 : s' ≠ 0 := by
    intro h0; rw [h0, map_zero] at w559941; exact zero_ne_one w559941
  have w660960 : (s' : K) ≠ 0 := fun h' => w782775 (Subtype.ext h')
  refine ⟨P, Q, ?_, ?_⟩
  · rw [hQ, v.v994837 w660960, w255612 h]
    simp [w877358.v121985, w559941]
  · rw [hP, hQ]
    push_cast
    field_simp

theorem w394416 {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K}
    (hs : AlgebraicIndependent k s) {Q : MvPolynomial (Fin n) k} (hQ : Q ≠ 0) : aeval s Q ≠ 0 :=
  fun h0 => hQ (hs.eq_zero_of_aeval_eq_zero Q h0)

theorem w235480 {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K}
    (hs : AlgebraicIndependent k s) {v : w877358 k K} (w573381 : ∀ i, v.w961495 (s i) 0) {v₀ : w877358 k (adjoin k (Set.range s))}
    (h : w070328 (adjoin k (Set.range s)).val v v₀ e) {Q : MvPolynomial (Fin n) k} (hQ : Q ≠ 0) :
    ∃ m : ℕ, v.v121985 (aeval s Q) = e * m := by
  have w713276 := w394416 hs hQ
  have hmem := w371957 (k := k) s Q
  have h1 : v.v121985 (aeval s Q) = e * v₀.v121985 ⟨aeval s Q, hmem⟩ := w255612 h ⟨aeval s Q, hmem⟩
  have h2 : 0 ≤ v.v121985 (aeval s Q) := (v.v364476 w713276).1 (w877358.w961495.aeval w573381 Q)
  have he : (0 : ℤ) < e := by exact_mod_cast h.1
  have h3 : 0 ≤ v₀.v121985 ⟨aeval s Q, hmem⟩ := by nlinarith
  refine ⟨(v₀.v121985 ⟨aeval s Q, hmem⟩).toNat, ?_⟩
  rw [h1, Int.toNat_of_nonneg h3]

theorem w522305 {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K}
    (hs : AlgebraicIndependent k s) {v : w877358 k K} (w573381 : ∀ i, v.w961495 (s i) 0) (P : MvPolynomial (Fin n) k) :
    P ≠ 0 → 0 < v.v121985 (aeval s P) → ∃ β, Prime β ∧ β ∣ P ∧ 0 < v.v121985 (aeval s β) := by
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ x hx =>
    intro _ hpos
    obtain ⟨u, rfl⟩ := hx
    have h1 : aeval s (u : MvPolynomial (Fin n) k) ≠ 0 := w394416 hs u.ne_zero
    have h2 : aeval s ((u⁻¹ : (MvPolynomial (Fin n) k)ˣ) : MvPolynomial (Fin n) k) ≠ 0 :=
      w394416 hs (u⁻¹).ne_zero
    have hu : aeval s (u : MvPolynomial (Fin n) k) * aeval s ((u⁻¹ : (MvPolynomial (Fin n) k)ˣ) : MvPolynomial (Fin n) k) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have h3 := congrArg v.v121985 hu
    rw [v.v232594 h1 h2, w877358.v976526] at h3
    have h4 := (v.v364476 h2).1 (w877358.w961495.aeval w573381 _)
    omega
  | h₃ a p ha hp ih =>
    intro hpa hpos
    have hp0 := w394416 hs hp.ne_zero
    have ha0 := w394416 hs ha
    rw [map_mul, v.v232594 hp0 ha0] at hpos
    by_cases hpp : 0 < v.v121985 (aeval s p)
    · exact ⟨p, hp, dvd_mul_right p a, hpp⟩
    · have : 0 < v.v121985 (aeval s a) := by omega
      obtain ⟨β, hβ, w524668, w746267⟩ := ih ha this
      exact ⟨β, hβ, dvd_mul_of_dvd_right w524668 p, w746267⟩

theorem w694750 {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K] {v : w877358 k K} (w573381 : w764325 s v) {v₀ : w877358 k (adjoin k (Set.range s))}
    (h : w070328 (adjoin k (Set.range s)).val v v₀ e) :
    ∃ (β : MvPolynomial (Fin n) k) (a : Fin n), aeval s β ≠ 0 ∧ v.v121985 (aeval s β) = e ∧ v.val (aeval s (pderiv a β)) = 1 := by
  have he : (0 : ℤ) < e := by exact_mod_cast h.1
  have hu0 := v₀.w366030
  have w676176 : ((v₀.w405995 : adjoin k (Set.range s)) : K) ≠ 0 := fun h' => hu0 (Subtype.ext h')
  have w494513 : v.v121985 ((v₀.w405995 : adjoin k (Set.range s)) : K) = e := by
    rw [w255612 h, w877358.w732602, mul_one]
  obtain ⟨P₀, Q₀, w686030, hPQ⟩ := w191586 hs w573381 h (v₀.w405995).2
    ((v.v364476 w676176).2 (by rw [w494513]; exact he.le))
  have w640784 : aeval s Q₀ ≠ 0 := by intro h0; rw [h0, map_zero] at w686030; exact zero_ne_one w686030
  have w202428 : v.v121985 (aeval s Q₀) = 0 := by simp [w877358.v121985, w686030]
  have w050550 : aeval s P₀ = ((v₀.w405995 : adjoin k (Set.range s)) : K) * aeval s Q₀ := by
    rw [hPQ]; field_simp
  have w634209 : aeval s P₀ ≠ 0 := by rw [w050550]; exact mul_ne_zero w676176 w640784
  have w232493 : v.v121985 (aeval s P₀) = e := by rw [w050550, v.v232594 w676176 w640784, w494513, w202428, add_zero]
  have w687938 : P₀ ≠ 0 := by rintro rfl; simp at w634209
  obtain ⟨β, hβ, w010988, w869705⟩ := w522305 hs w573381.1 P₀ w687938 (by rw [w232493]; exact he)
  have w814361 : aeval s β ≠ 0 := w394416 hs hβ.ne_zero
  obtain ⟨r, hr⟩ := w010988
  have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact w687938 hr
  have w342705 := w394416 hs hr0
  have w054397 : v.v121985 (aeval s β) ≤ e := by
    have h1 : v.v121985 (aeval s P₀) = v.v121985 (aeval s β) + v.v121985 (aeval s r) := by
      rw [hr, map_mul, v.v232594 w814361 w342705]
    have h2 := (v.v364476 w342705).1 (w877358.w961495.aeval w573381.1 r)
    omega
  obtain ⟨m, hm⟩ := w235480 hs w573381.1 h hβ.ne_zero
  have w141715 : v.v121985 (aeval s β) = e := by
    rw [hm] at w869705 w054397 ⊢
    have hm1 : m = 1 := by
      rcases Nat.lt_or_ge m 2 with h2 | h2
      · interval_cases m
        · simp at w869705
        · rfl
      · have : (e : ℤ) * 2 ≤ e * m := by exact_mod_cast Nat.mul_le_mul_left e h2
        nlinarith
    subst hm1; simp
  have hdvd : ∀ Q, v.w961495 (aeval s Q) 1 → β ∣ Q := by
    intro Q hQ
    by_cases w307765 : Q = 0
    · simp [w307765]
    have w759951 := w394416 hs w307765
    obtain ⟨w246276, w125084⟩ := w235480 hs w573381.1 h w307765
    have h1 : 1 ≤ v.v121985 (aeval s Q) := (v.v364476 w759951).1 hQ
    have hQe : (e : ℤ) ≤ v.v121985 (aeval s Q) := by
      rw [w125084] at h1 ⊢
      have : 1 ≤ w246276 := by
        rcases Nat.eq_zero_or_pos w246276 with h0 | h0
        · subst h0; simp at h1
        · exact h0
      have : (e : ℤ) * 1 ≤ e * w246276 := by exact_mod_cast Nat.mul_le_mul_left e this
      linarith
    have w441031 : aeval s Q / aeval s β ∈ adjoin k (Set.range s) :=
      div_mem (w371957 (k := k) s Q) (w371957 (k := k) s β)
    have w183313 : v.w961495 (aeval s Q / aeval s β) 0 := by
      rw [v.v364476 (div_ne_zero w759951 w814361), v.w620740 w759951 w814361]; omega
    obtain ⟨P', Q', w533394, hy⟩ := w191586 hs w573381 h w441031 w183313
    have w970897 : aeval s Q' ≠ 0 := by intro h0; rw [h0, map_zero] at w533394; exact zero_ne_one w533394
    have heq : aeval s (Q * Q') = aeval s (β * P') := by
      rw [map_mul, map_mul]
      field_simp at hy
      linear_combination hy
    have heq' : Q * Q' = β * P' := (algebraicIndependent_iff_injective_aeval.1 hs) heq
    rcases hβ.dvd_or_dvd ⟨P', heq'⟩ with h' | h'
    · exact h'
    · exfalso
      obtain ⟨r', hr'⟩ := h'
      have w424520 : r' ≠ 0 := by
        rintro rfl; rw [mul_zero] at hr'; rw [hr', map_zero] at w970897; exact w970897 rfl
      have w651968 := w394416 hs w424520
      have h3 : v.v121985 (aeval s Q') = v.v121985 (aeval s β) + v.v121985 (aeval s r') := by
        rw [hr', map_mul, v.v232594 w814361 w651968]
      have w273056 : v.v121985 (aeval s Q') = 0 := by simp [w877358.v121985, w533394]
      have h4 := (v.v364476 w651968).1 (w877358.w961495.aeval w573381.1 r')
      omega
  obtain ⟨a, ha⟩ := w185823 hβ.irreducible
  refine ⟨β, a, w814361, w141715, ?_⟩
  have h0 := w877358.w961495.aeval w573381.1 (pderiv a β)
  have h1 : ¬ v.w961495 (aeval s (pderiv a β)) 1 := fun h' => ha (hdvd _ h')
  rw [w877358.w000389] at h0
  rw [w877358.w263539] at h1
  exact le_antisymm h0 (not_lt.1 h1)

theorem w405811 {E L : Type} [Field E] [Field L] [Algebra E L] [FiniteDimensional E L]
    (hp : ∀ p : ℕ, p.Prime → (p : E) = 0 → Module.finrank E L < p) : Algebra.IsSeparable E L := by
  refine ⟨fun x => ?_⟩
  have hint : IsIntegral E x := IsIntegral.of_finite E x
  have hirr := minpoly.irreducible hint
  have w795580 : (minpoly E x).natDegree ≤ Module.finrank E L := minpoly.natDegree_le x
  have hpos : 0 < (minpoly E x).natDegree := minpoly.natDegree_pos hint
  obtain ⟨q, hq⟩ := CharP.exists E
  have := hq
  rcases CharP.char_is_prime_or_zero E q with hqp | w190203
  · rcases Polynomial.separable_or q hirr with h | ⟨_, g, _, hg⟩
    · exact h
    · exfalso
      have h1 := hp q hqp (CharP.cast_eq_zero E q)
      have h2 : (minpoly E x).natDegree = g.natDegree * q := by rw [← hg, Polynomial.natDegree_expand]
      have hg0 : g.natDegree ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at h2
        omega
      have h3 : q ≤ g.natDegree * q := Nat.le_mul_of_pos_left q (Nat.pos_of_ne_zero hg0)
      omega
  · subst w190203
    have := CharP.charP_to_charZero E
    exact hirr.separable

theorem w577045 {K : Type} [Field K] [Algebra k K] {n : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K] [Algebra.IsSeparable (adjoin k (Set.range s)) K] :
    ∃ D : Fin n → Derivation k K K, ∀ a b, D a (s b) = if a = b then 1 else 0 := by
  classical
  let F := adjoin k (Set.range s)
  let t : Fin n → F := fun i => ⟨s i, subset_adjoin k _ (Set.mem_range_self i)⟩
  letI : Algebra (MvPolynomial (Fin n) k) F := (aeval t).toRingHom.toAlgebra
  letI : Algebra (MvPolynomial (Fin n) k) K := (aeval s).toRingHom.toAlgebra
  have w107972 : ∀ P : MvPolynomial (Fin n) k, ((aeval t P : F) : K) = aeval s P := by
    intro P
    have := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := k) t F.val) P
    simpa [t] using this
  have : IsScalarTower (MvPolynomial (Fin n) k) F K := IsScalarTower.of_algebraMap_eq (fun P => (w107972 P).symm)
  have : IsScalarTower k (MvPolynomial (Fin n) k) K := IsScalarTower.of_algebraMap_eq (fun c => ((aeval s).commutes c).symm)
  have hinj : Function.Injective (aeval s : MvPolynomial (Fin n) k →ₐ[k] K) :=
    (algebraicIndependent_iff_injective_aeval).mp hs
  have : FaithfulSMul (MvPolynomial (Fin n) k) F := by
    refine (faithfulSMul_iff_algebraMap_injective _ _).mpr fun P Q h => hinj ?_
    have h' := congrArg (fun z : F => (z : K)) h
    change ((aeval t P : F) : K) = ((aeval t Q : F) : K) at h'
    rwa [w107972, w107972] at h'
  have : IsFractionRing (MvPolynomial (Fin n) k) F := IsFractionRing.of_field (MvPolynomial (Fin n) k) F (fun z => by
    obtain ⟨r, q, h⟩ := (mem_adjoin_range_iff k s (z : K)).mp z.2
    refine ⟨r, q, Subtype.ext ?_⟩
    change (z : K) = ((aeval t r / aeval t q : F) : K)
    rw [IntermediateField.coe_div, w107972, w107972]
    exact h)
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) k) F :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := F) (nonZeroDivisors _)
  have : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) k) K := Algebra.FormallyEtale.comp _ F K
  have hbc := KaehlerDifferential.isBaseChange_of_formallyEtale k (MvPolynomial (Fin n) k) K
  refine ⟨fun a => KaehlerDifferential.linearMapEquivDerivation k K (hbc.lift
    ((KaehlerDifferential.linearMapEquivDerivation k (MvPolynomial (Fin n) k)).symm
      (MvPolynomial.mkDerivation k (fun i => if a = i then (1 : K) else 0)))), fun a b => ?_⟩
  have w718680 : s b = algebraMap (MvPolynomial (Fin n) k) K (X b) := by
    change s b = aeval s (X b)
    simp
  rw [w718680]
  change hbc.lift _ (KaehlerDifferential.D k K (algebraMap (MvPolynomial (Fin n) k) K (X b))) = _
  rw [← KaehlerDifferential.map_D k k (MvPolynomial (Fin n) k) K, IsBaseChange.lift_eq]
  change Derivation.liftKaehlerDifferential _ (KaehlerDifferential.D k _ (X b)) = _
  rw [Derivation.liftKaehlerDifferential_comp_D, MvPolynomial.mkDerivation_X]

theorem w374022 {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K}
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) {v : w877358 k K}
    {v₀ : w877358 k (adjoin k (Set.range s))} (h : w070328 (adjoin k (Set.range s)).val v v₀ e) :
    ∃ ψ : v949032 v₀ →ₐ[k] v949032 v, (∀ a, ψ (v040221 v₀ a) = v040221 v ((adjoin k (Set.range s)).val a)) ∧ 0 < v857391 ψ ∧
      e * v857391 ψ ≤ Module.finrank (adjoin k (Set.range s)) K := by
  have hsep : Algebra.IsSeparable (adjoin k (Set.range s)) K := w405811 fun p hpr hp0 => hp p hpr (by
    have : algebraMap k (adjoin k (Set.range s)) (p : k) = 0 := by rw [map_natCast]; exact hp0
    exact (map_eq_zero_iff _ (algebraMap k (adjoin k (Set.range s))).injective).1 this)
  have key : ∀ E : IntermediateField k K, E = adjoin k (Set.range s) →
      Algebra.IsSeparable E K ∧ Module.finrank E K = Module.finrank (adjoin k (Set.range s)) K := by
    rintro E rfl; exact ⟨hsep, rfl⟩
  obtain ⟨w974988, hrk⟩ := key (adjoin k (Set.range s)).val.fieldRange (fieldRange_val _)
  have hpos : 0 < v857391 (adjoin k (Set.range s)).val := by
    unfold v857391; rw [hrk]; exact Module.finrank_pos
  obtain ⟨S, w221971, w511031, hS1, hS2, w578794, w224482⟩ := w794760 (adjoin k (Set.range s)).val hpos v₀
  obtain ⟨w651042, hee⟩ := (hS1 v e).1 h
  obtain ⟨ψ, hψ⟩ := w802534 (adjoin k (Set.range s)).val h
  refine ⟨ψ, hψ, ?_, ?_⟩
  · rw [hS2 v w651042 ψ hψ]; exact w578794 v w651042
  · rw [hS2 v w651042 ψ hψ, hee]
    have : w221971 v * w511031 v ≤ ∑ w ∈ S, w221971 w * w511031 w :=
      Finset.single_le_sum (f := fun w => w221971 w * w511031 w) (fun _ _ => Nat.zero_le _) w651042
    rw [w224482] at this
    unfold v857391 at this; rw [hrk] at this; exact this

theorem w471035 {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K}
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) {v : w877358 k K}
    {v₀ : w877358 k (adjoin k (Set.range s))} (h : w070328 (adjoin k (Set.range s)).val v v₀ e) : (e : k) ≠ 0 := by
  obtain ⟨ψ, -, hpos, hle⟩ := w374022 hp h
  have he : 0 < e := h.1
  have hle' : e ≤ Module.finrank (adjoin k (Set.range s)) K := le_trans (Nat.le_mul_of_pos_right e hpos) hle
  intro h0
  obtain ⟨p, hchar⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hpr | hp0
  · have hdvd : p ∣ e := (CharP.cast_eq_zero_iff k p e).1 h0
    have hlt := hp p hpr (CharP.cast_eq_zero k p)
    have := Nat.le_of_dvd he hdvd
    omega
  · subst hp0
    have : CharZero k := CharP.charP_to_charZero k
    exact (Nat.cast_ne_zero.2 he.ne') h0

theorem w166908 {K : Type} [Field K] [Algebra k K] (v : w877358 k K) (y : w770264 v) :
    v040221 v (y : K) = IsLocalRing.residue (w770264 v) y := by
  simp [v040221, y.2]

theorem w682735 {K : Type} [Field K] [Algebra k K] (v : w877358 k K) {g : K} :
    v.w961495 g 0 ↔ g ∈ w770264 v := by
  rw [v.w000389, Valuation.mem_valuationSubring_iff]

theorem w977955 {K : Type} [Field K] [Algebra k K] (v : w877358 k K) (y : w770264 v) :
    IsUnit y ↔ v.val (y : K) = 1 := by
  have hy1 : v.val (y : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 y.2
  constructor
  · intro hu
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 hu
    have hw' : (y : K) * (w : K) = 1 := by
      have := congrArg (fun z : w770264 v => (z : K)) hw
      simpa using this
    have hw1 : v.val (w : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 w.2
    by_contra w713276
    have hlt : v.val (y : K) < 1 := lt_of_le_of_ne hy1 w713276
    have h2 : v.val (y : K) * v.val (w : K) ≤ v.val (y : K) * 1 := by gcongr
    rw [← map_mul, hw', map_one, mul_one] at h2
    exact absurd (lt_of_le_of_lt h2 hlt) (lt_irrefl _)
  · intro h1
    have hy0 : (y : K) ≠ 0 := by
      intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
    have hmem : (y : K)⁻¹ ∈ w770264 v := by
      rw [Valuation.mem_valuationSubring_iff, map_inv₀, h1, inv_one]
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    simp [mul_inv_cancel₀ hy0]

theorem w598985 {K : Type} [Field K] [Algebra k K] (v : w877358 k K) (y : w770264 v) :
    (IsLocalRing.residue (w770264 v) y = 0 → v.w961495 (y : K) 1) ∧ (IsLocalRing.residue (w770264 v) y ≠ 0 → ¬ v.w961495 (y : K) 1) := by
  have hy1 : v.val (y : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 y.2
  rw [v.w263539]
  constructor
  · intro h0
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      w977955] at h0
    exact lt_of_le_of_ne hy1 h0
  · intro h0
    rw [Ne, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not,
      w977955] at h0
    rw [h0]; exact lt_irrefl _

theorem w498305 {K : Type} [Field K] [Algebra k K] (v : w877358 k K) (q : Polynomial (w770264 v))
    (x₀ : w770264 v) : (q.map (SubringClass.subtype (w770264 v))).eval (x₀ : K) = ((q.eval x₀ : w770264 v) : K) ∧
      IsLocalRing.residue (w770264 v) (q.eval x₀) =
        (q.map (IsLocalRing.residue (w770264 v))).eval (IsLocalRing.residue (w770264 v) x₀) := by
  constructor
  · have := Polynomial.eval₂_hom (p := q) (SubringClass.subtype (w770264 v)) x₀
    rw [Polynomial.eval_map]; exact this
  · rw [Polynomial.eval_map, Polynomial.eval₂_hom]

theorem w652419 {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} {v : w877358 k K}
    {v₀ : w877358 k (adjoin k (Set.range s))} (h : w070328 (adjoin k (Set.range s)).val v v₀ e) (a : adjoin k (Set.range s))
    (ha : v₀.w961495 a 0) : v.w961495 (a : K) 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  · have hK : (a : K) ≠ 0 := by simpa using ha0
    rw [v.v364476 hK]; rw [v₀.v364476 ha0] at ha
    have h2 : v.v121985 (a : K) = e * v₀.v121985 a := h.2 a
    rw [h2]; exact mul_nonneg (Nat.cast_nonneg e) ha

theorem w591739 {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) {v : w877358 k K} (w573381 : w764325 s v)
    {v₀ : w877358 k (adjoin k (Set.range s))} (h : w070328 (adjoin k (Set.range s)).val v v₀ e) (x : K) (hx : v.w961495 x 0) :
    ∃ f : Polynomial K, (∀ i, ∃ P Q : MvPolynomial (Fin n) k, v.val (aeval s Q) = 1 ∧ f.coeff i = aeval s P / aeval s Q) ∧
      v.w961495 (f.eval x) 1 ∧ ¬ v.w961495 (f.derivative.eval x) 1 := by
  obtain ⟨ψ, hψ, hpos, hle⟩ := w374022 hp h
  have : FiniteDimensional ψ.fieldRange (v949032 v) := Module.finite_of_finrank_pos hpos
  have : Algebra.IsSeparable ψ.fieldRange (v949032 v) := w405811 fun p hpr hp0 => by
    have hk : (p : k) = 0 := (map_eq_zero_iff (algebraMap k ψ.fieldRange) (algebraMap k ψ.fieldRange).injective).1
      (by rw [map_natCast]; exact hp0)
    have h1 := hp p hpr hk
    have h2 : v857391 ψ ≤ e * v857391 ψ := Nat.le_mul_of_pos_left _ h.1
    exact lt_of_le_of_lt (le_trans h2 hle) h1
  have hx' : x ∈ w770264 v := (w682735 v).1 hx
  let x₀ : w770264 v := ⟨x, hx'⟩
  have w321301 : (minpoly ψ.fieldRange (IsLocalRing.residue (w770264 v) x₀)).Separable :=
    Algebra.IsSeparable.isSeparable _ _
  have hρ : ∀ z : w770264 v₀, ((z : adjoin k (Set.range s)) : K) ∈ w770264 v := fun z =>
    (w682735 v).1 (w652419 h _ ((w682735 v₀).2 z.2))
  let g : w770264 v₀ →+* K := (algebraMap (adjoin k (Set.range s)) K).comp (SubringClass.subtype (w770264 v₀))
  let ρ : w770264 v₀ →+* w770264 v := g.codRestrict (w770264 v) hρ
  let τ : w770264 v₀ →+* v949032 v := ψ.toRingHom.comp (IsLocalRing.residue (w770264 v₀))
  have hτ : (IsLocalRing.residue (w770264 v)).comp ρ = τ := by
    ext z
    simp only [RingHom.comp_apply]
    rw [← w166908]
    have h3 := w166908 v₀ z
    change v040221 v ((z : adjoin k (Set.range s)) : K) = ψ (IsLocalRing.residue (w770264 v₀) z)
    rw [← h3]; exact (hψ _).symm
  have hlift : (minpoly ψ.fieldRange (IsLocalRing.residue (w770264 v) x₀)).map (algebraMap ψ.fieldRange (v949032 v)) ∈
      Polynomial.lifts τ := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro i
    rw [Polynomial.coeff_map]
    obtain ⟨y, hy⟩ := AlgHom.mem_fieldRange.1 ((minpoly ψ.fieldRange (IsLocalRing.residue (w770264 v) x₀)).coeff i).2
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨z, hy⟩
  obtain ⟨f₀, hf₀⟩ := (Polynomial.mem_lifts _).1 hlift
  refine ⟨(f₀.map ρ).map (SubringClass.subtype (w770264 v)), ?_, ?_, ?_⟩
  · intro i
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    obtain ⟨P, Q, hQ, hPQ⟩ := w191586 hs w573381 h
      (g := (((f₀.coeff i : w770264 v₀) : adjoin k (Set.range s)) : K)) (SetLike.coe_mem _)
      ((w682735 v).2 (hρ _))
    exact ⟨P, Q, hQ, hPQ⟩
  · obtain ⟨h1, h2⟩ := w498305 v (f₀.map ρ) x₀
    have w860464 : ((f₀.map ρ).map (SubringClass.subtype (w770264 v))).eval x = _ := h1
    rw [w860464]
    apply (w598985 v _).1
    rw [h2, Polynomial.map_map, hτ, hf₀, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval _ _
  · rw [Polynomial.derivative_map]
    obtain ⟨h1, h2⟩ := w498305 v (f₀.map ρ).derivative x₀
    have w860464 : ((f₀.map ρ).derivative.map (SubringClass.subtype (w770264 v))).eval x = _ := h1
    rw [w860464]
    apply (w598985 v _).2
    rw [h2, ← Polynomial.derivative_map, Polynomial.map_map, hτ, hf₀, Polynomial.derivative_map,
      Polynomial.eval_map_algebraMap]
    exact w321301.aeval_derivative_ne_zero (minpoly.aeval _ _)

theorem w345681 {K : Type} [Field K] [Algebra k K] (D : Derivation k K K) (f : Polynomial K) (x : K) :
    D (f.eval x) = f.derivative.eval x * D x + f.sum (fun i a => D a * x ^ i) := by
  rw [Polynomial.eval_eq_sum, Polynomial.derivative_eval]
  simp only [Polynomial.sum_def, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

theorem w695724 {K : Type} [Field K] [Algebra k K] (v : w877358 k K) {b : K} {e : ℕ} (h0 : b ≠ 0)
    (w472461 : v.v121985 b = e) : b / v.w405995 ^ e ≠ 0 ∧ v.v121985 (b / v.w405995 ^ e) = 0 ∧ v.w961495 (b / v.w405995 ^ e) 0 ∧
      v.val (b / v.w405995 ^ e) = 1 ∧ b = v.w405995 ^ e * (b / v.w405995 ^ e) := by
  have hu := v.w366030
  have hw : b / v.w405995 ^ e ≠ 0 := div_ne_zero h0 (pow_ne_zero _ hu)
  have ho : v.v121985 (b / v.w405995 ^ e) = 0 := by
    rw [v.w620740 h0 (pow_ne_zero _ hu), v.v182947, w877358.w732602, w472461]; ring
  refine ⟨hw, ho, (v.v364476 hw).2 ho.ge, ?_, ?_⟩
  · rw [v.v994837 hw, ho]; rfl
  · field_simp

theorem w313722 {K : Type} [Field K] [Algebra k K] (D : Derivation k K K) (π w : K) (e : ℕ) :
    D (π ^ e * w) = π ^ e * D w + (e : K) * w * π ^ (e - 1) * D π := by
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

theorem w439997 {K : Type} [Field K] [Algebra k K] (v : w877358 k K) (D : Derivation k K K)
    (hD : ∀ g, v.w961495 g 0 → v.w961495 (D g) 0) {b : K} {e : ℕ} (he : 0 < e) (h0 : b ≠ 0) (w472461 : v.v121985 b = e) :
    v.w961495 (D b) ((e : ℤ) - 1) := by
  obtain ⟨hw, -, hw0, -, hb⟩ := w695724 v h0 w472461
  rw [hb, w313722]
  have w452736 : v.w961495 v.w405995 0 := (v.v364476 v.w366030).2 (by simp)
  have w237831 : v.w961495 v.w405995 1 := (v.v364476 v.w366030).2 (by simp)
  refine w877358.w961495.add ?_ ?_
  · have := (w237831.pow e).mul (hD _ hw0)
    exact this.mono (by push_cast; omega)
  · have h1 : v.w961495 ((e : K) * (b / v.w405995 ^ e)) 0 := by
      have := (v.w133803 (e : k)).mul hw0
      simpa using this
    have h2 := (h1.mul (w237831.pow (e - 1))).mul (hD _ w452736)
    exact h2.mono (by push_cast [Nat.cast_sub (show 1 ≤ e by omega)]; omega)

theorem w255304 {K : Type} [Field K] [Algebra k K] (v : w877358 k K) (D : Derivation k K K) {b : K} {e : ℕ}
    (he : 0 < e) (w789554 : (e : k) ≠ 0) (h0 : b ≠ 0) (w472461 : v.v121985 b = e) (w826361 : v.w961495 (D b) ((e : ℤ) - 1)) :
    ∀ c : ℕ, 1 ≤ c → (∀ g, v.w961495 g 0 → v.w961495 (D g) (-c)) → v.w961495 (D v.w405995) (1 - c) := by
  intro c hc hb
  obtain ⟨hw, hwo, hw0, -, hbe⟩ := w695724 v h0 w472461
  set w := b / v.w405995 ^ e
  have w237831 : v.w961495 v.w405995 1 := (v.v364476 v.w366030).2 (by simp)
  have key : (e : K) * w * v.w405995 ^ (e - 1) * D v.w405995 = D b - v.w405995 ^ e * D w := by
    conv_rhs => rw [hbe, w313722]
    ring
  have w112245 : v.w961495 ((e : K) * w * v.w405995 ^ (e - 1) * D v.w405995) (((e : ℤ) - 1) + (1 - c)) := by
    rw [key]
    refine w877358.w961495.v121055 (w826361.mono (by omega)) ?_
    have := (w237831.pow e).mul (hb w hw0)
    exact this.mono (by push_cast; omega)
  have w185869 : (e : K) = algebraMap k K (e : k) := by simp
  have w416294 : (e : K) * w * v.w405995 ^ (e - 1) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ hw) (pow_ne_zero _ v.w366030)
    rw [w185869]; exact (map_ne_zero _).2 w789554
  have hUo : v.v121985 ((e : K) * w * v.w405995 ^ (e - 1)) = (e : ℤ) - 1 := by
    have hc0 : (e : K) ≠ 0 := by rw [w185869]; exact (map_ne_zero _).2 w789554
    rw [v.v232594 (mul_ne_zero hc0 hw) (pow_ne_zero _ v.w366030), v.v232594 hc0 hw, hwo, v.v182947,
      w877358.w732602, w185869, w877358.w621130]
    push_cast [Nat.cast_sub (show 1 ≤ e by omega)]; ring
  refine w877358.w961495.v058612 w112245 ?_
  rw [v.v364476 w416294, hUo]; omega

theorem w943136 {K : Type} [Field K] [Algebra k K] (v : w877358 k K) (D : Derivation k K K) (π : K)
    (w237831 : v.v121985 π = 1)
    (hS : ∀ x, v.w961495 x 0 → ∃ f : Polynomial K, (∀ i, v.w961495 (f.coeff i) 0 ∧ v.w961495 (D (f.coeff i)) 0) ∧ v.w961495 (f.eval x) 1 ∧
      ¬ v.w961495 (f.derivative.eval x) 1)
    (hπ : ∀ c : ℕ, 1 ≤ c → (∀ g, v.w961495 g 0 → v.w961495 (D g) (-c)) → v.w961495 (D π) (1 - c))
    (hfin : ∃ c : ℕ, ∀ g, v.w961495 g 0 → v.w961495 (D g) (-c)) : ∀ g, v.w961495 g 0 → v.w961495 (D g) 0 := by
  have w452736 : π ≠ 0 := by
    intro h; rw [h, w877358.v511322] at w237831; exact absurd w237831 (by decide)
  have step : ∀ c : ℕ, (∀ g, v.w961495 g 0 → v.w961495 (D g) (-((c + 1 : ℕ) : ℤ))) → ∀ g, v.w961495 g 0 → v.w961495 (D g) (-c) := by
    intro c hb x hx
    obtain ⟨f, hf, hfx, hf'⟩ := hS x hx
    have w372603 := hπ (c + 1) (by omega) hb
    set y := f.eval x / π
    have hy : v.w961495 y 0 := by
      by_cases h : f.eval x = 0
      · simp [y, h]
      rw [v.v364476 h] at hfx
      rw [v.v364476 (div_ne_zero h w452736), v.w620740 h w452736, w237831]; omega
    have hfy : f.eval x = π * y := by simp only [y]; field_simp
    have hsum : v.w961495 (f.sum (fun i a => D a * x ^ i)) 0 := by
      rw [Polynomial.sum_def]
      refine w877358.w961495.v078602 fun i _ => ?_
      simpa using (hf i).2.mul (hx.pow i)
    have w959050 : v.w961495 π 1 := (v.v364476 w452736).2 w237831.ge
    have w715361 : v.w961495 (D (f.eval x)) (-c) := by
      rw [hfy, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine w877358.w961495.add ?_ ?_
      · exact (w959050.mul (hb y hy)).mono (by push_cast; omega)
      · exact (hy.mul w372603).mono (by push_cast; omega)
    have w137697 : v.w961495 (f.derivative.eval x * D x) (0 + -c) := by
      have e1 : f.derivative.eval x * D x = D (f.eval x) - f.sum (fun i a => D a * x ^ i) := by
        rw [w345681]; ring
      rw [e1, zero_add]
      exact w715361.v121055 (hsum.mono (by omega))
    exact w877358.w961495.v058612 w137697 (by simpa using hf')
  obtain ⟨c, hc⟩ := hfin
  induction c with
  | zero => simpa using hc
  | succ c ih => exact ih (step c hc)

theorem w221188 {K : Type} [Field K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (g : Fin n → K)
    (a : Fin n) : (M.updateCol a (M.mulVec g)).det = M.det * g a := by
  have h := congrFun (Matrix.cramer_eq_adjugate_mulVec M (M.mulVec g)) a
  rw [Matrix.cramer_apply, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  rw [h]; simp

theorem w899450 {K : Type} [Field K] {n : ℕ} (a : Fin n) (x : Fin n → K) :
    ((1 : Matrix (Fin n) (Fin n) K).updateCol a x).det = x a := by
  have h := congrFun (Matrix.cramer_eq_adjugate_mulVec (1 : Matrix (Fin n) (Fin n) K) x) a
  rw [Matrix.cramer_apply, Matrix.adjugate_one, Matrix.one_mulVec] at h
  exact h

theorem w967416 {K : Type} [Field K] [Algebra k K] (v : w877358 k K) {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (a : Fin n) (m : ℤ) (h1 : ∀ i j, j ≠ a → v.w961495 (N i j) 0) (h2 : ∀ i, v.w961495 (N i a) m) :
    v.w961495 N.det m := by
  rw [Matrix.det_apply]
  refine w877358.w961495.v078602 fun σ _ => ?_
  have hp : v.w961495 (∏ i, N (σ i) i) (∑ i, if i = a then m else 0) :=
    w877358.w961495.v227210 fun i _ => by
      by_cases h : i = a
      · subst h; simpa using h2 (σ i)
      · simpa [h] using h1 (σ i) i h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa [h] using hp
  · simpa [h, Units.smul_def] using hp.v480196

theorem w585496 {K : Type} [Field K] [Algebra k K] (v : w877358 k K) (D : Derivation k K K) {n : ℕ}
    (s : Fin n → K) (hs0 : ∀ j, v.w961495 (s j) 0) (hD : ∀ j, v.w961495 (D (s j)) 0) (P Q : MvPolynomial (Fin n) k)
    (hQ : v.val (aeval s Q) = 1) : v.w961495 (aeval s P / aeval s Q) 0 ∧ v.w961495 (D (aeval s P / aeval s Q)) 0 := by
  have w307765 : aeval s Q ≠ 0 := by intro h; rw [h, map_zero] at hQ; exact zero_ne_one hQ
  have hinv : v.w961495 (aeval s Q)⁻¹ 0 := by
    rw [w877358.w000389, map_inv₀, hQ, inv_one]
  have w758293 : ∀ R : MvPolynomial (Fin n) k, v.w961495 (D (aeval s R)) 0 := by
    intro R
    rw [w795025]
    exact w877358.w961495.v078602 fun j _ => by simpa using (w877358.w961495.aeval hs0 (pderiv j R)).mul (hD j)
  have hP := w877358.w961495.aeval hs0 P
  have hQ' := w877358.w961495.aeval hs0 Q
  refine ⟨by simpa [div_eq_mul_inv] using hP.mul hinv, ?_⟩
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  refine w877358.w961495.add ?_ ?_
  · have := hP.mul ((hinv.pow 2).mul (w758293 Q))
    simpa using this.v480196
  · simpa using hinv.mul (w758293 P)

theorem w983660 {K : Type} [Field K] [Algebra k K] {n e : ℕ} {s : Fin n → K} (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) {v : w877358 k K} (w573381 : w764325 s v)
    {v₀} (h : w070328 (adjoin k (Set.range s)).val v v₀ e) : (∀ D, w746031 v D → v.w961495 (v511422 D s) (e - 1)) ∧
      ∃ D, w746031 v D ∧ v511422 D s ≠ 0 ∧ v.v121985 (v511422 D s) = e - 1 := by
  obtain ⟨β, a, w814361, w520691, hga⟩ := w694750 hs w573381 h
  have he : 0 < e := h.1
  have hs0 : ∀ j, v.w961495 (s j) 0 := w573381.1
  set g : Fin n → K := fun j => aeval s (pderiv j β) with hg
  have hg0 : ∀ j, v.w961495 (g j) 0 := fun j => w877358.w961495.aeval hs0 _
  have w854799 : v.val (g a) = 1 := hga
  have w722207 : g a ≠ 0 := by intro h0; rw [h0, map_zero] at w854799; exact zero_ne_one w854799
  have w018465 : v.v121985 (g a) = 0 := by
    have h1 := (v.v364476 w722207).1 (hg0 a)
    have h2 : ¬ v.w961495 (g a) 1 := by rw [w877358.w263539, w854799]; exact lt_irrefl _
    rw [v.v364476 w722207] at h2; omega
  have w237831 : v.w961495 v.w405995 1 := (v.v364476 v.w366030).2 (by simp)
  constructor
  · intro D hD
    have w826361 : ∀ i, v.w961495 (D i (aeval s β)) ((e : ℤ) - 1) := fun i =>
      w439997 v (D i) (fun x hx => hD i x hx) he w814361 w520691
    set M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => D i (s j) with hM
    have hMg : M.mulVec g = fun i => D i (aeval s β) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, M, g, Matrix.of_apply, w795025, mul_comm]
    have w112245 : v.w961495 (M.updateCol a (M.mulVec g)).det ((e : ℤ) - 1) := by
      refine w967416 v _ a _ (fun i j hj => ?_) (fun i => ?_)
      · rw [Matrix.updateCol_ne hj]; exact hD i _ (hs0 j)
      · rw [Matrix.updateCol_self, hMg]; exact w826361 i
    rw [w221188] at w112245
    show v.w961495 M.det _
    refine w877358.w961495.v058612 (m := 0) (u := g a) ?_ ?_
    · rw [zero_add, mul_comm]; exact w112245
    · rw [zero_add, v.v364476 w722207, w018465]; omega
  · have : Algebra.IsSeparable (adjoin k (Set.range s)) K := w405811 fun p hp' h0 =>
      hp p hp' ((algebraMap k (adjoin k (Set.range s))).injective (by rw [map_natCast, map_zero]; exact h0))
    obtain ⟨d, hd⟩ := w577045 hs
    have w789554 := w471035 hp h
    have w549444 : v.w961495 (g a)⁻¹ 0 := by rw [w877358.w000389, map_inv₀, w854799, inv_one]
    let x : Fin n → K := fun i => if i = a then v.w405995 ^ (e - 1) * (g a)⁻¹ else -(g i * (g a)⁻¹)
    let D : Fin n → Derivation k K K := fun i =>
      if i = a then (v.w405995 ^ (e - 1) * (g a)⁻¹) • d a else d i - (g i * (g a)⁻¹) • d a
    have hDs : ∀ i j, D i (s j) = (Matrix.updateCol (1 : Matrix (Fin n) (Fin n) K) a x) i j := by
      intro i j
      by_cases hj : j = a
      · subst hj
        rw [Matrix.updateCol_self]
        by_cases hi : i = j
        · subst hi; simp [D, x, hd]
        · simp [D, x, hd, hi]
      · rw [Matrix.updateCol_ne hj, Matrix.one_apply]
        by_cases hi : i = a
        · subst hi; simp [D, hd, Ne.symm hj]
        · simp [D, hd, hi, Ne.symm hj]
    have w852501 : ∀ i j, v.w961495 (D i (s j)) 0 := by
      intro i j
      rw [hDs]
      by_cases hj : j = a
      · subst hj
        rw [Matrix.updateCol_self]
        by_cases hi : i = j
        · simp only [x, hi, ite_true]
          exact ((w237831.pow (e - 1)).mono (by positivity)).mul w549444 |>.mono (by simp)
        · simp only [x, hi, ite_false]
          exact ((hg0 i).mul w549444).v480196.mono (by simp)
      · rw [Matrix.updateCol_ne hj, Matrix.one_apply]
        split_ifs
        · exact v.w520859
        · exact v.w874764 0
    have w787461 : ∀ b, d b (aeval s β) = g b := by
      intro b
      rw [w795025]
      simp [hd, g]
    have w509188 : ∀ i, v.w961495 (D i (aeval s β)) ((e : ℤ) - 1) := by
      intro i
      by_cases hi : i = a
      · subst hi
        have : D i (aeval s β) = v.w405995 ^ (e - 1) := by
          simp only [D, ite_true, Derivation.smul_apply, w787461, smul_eq_mul]
          field_simp
        rw [this]
        exact (w237831.pow (e - 1)).mono (by push_cast [Nat.cast_sub (show 1 ≤ e by omega)]; omega)
      · have : D i (aeval s β) = 0 := by
          simp only [D, hi, ite_false, Derivation.sub_apply, Derivation.smul_apply, w787461, smul_eq_mul]
          field_simp; ring
        rw [this]; exact v.w874764 _
    have w083319 : v511422 D s = v.w405995 ^ (e - 1) * (g a)⁻¹ := by
      unfold v511422
      have : (Matrix.of fun i j => D i (s j)) = Matrix.updateCol 1 a x := by
        ext i j; exact hDs i j
      rw [this, w899450]; simp [x]
    refine ⟨D, fun i y hy => ?_, ?_, ?_⟩
    · refine w943136 v (D i) v.w405995 v.w732602 (fun z hz => ?_)
        (w255304 v (D i) he w789554 w814361 w520691 (w509188 i)) (w158616 hs w573381 (D i) (w852501 i)) y hy
      obtain ⟨f, w639332, hfx, hf'⟩ := w591739 hs hp w573381 h z hz
      refine ⟨f, fun l => ?_, hfx, hf'⟩
      obtain ⟨P, Q, hQ, hc⟩ := w639332 l
      rw [hc]
      exact w585496 v (D i) s hs0 (w852501 i) P Q hQ
    · rw [w083319]; exact mul_ne_zero (pow_ne_zero _ v.w366030) (inv_ne_zero w722207)
    · rw [w083319, v.v232594 (pow_ne_zero _ v.w366030) (inv_ne_zero w722207), v.v182947, w877358.w732602, w877358.w926864,
        w018465]
      push_cast [Nat.cast_sub (show 1 ≤ e by omega)]; ring
def w510074 (S : w593071 k) (δ J : S.R) : Prop := δ ∉ S.I ∧ J ∉ S.I ∧ ∃ (N : Matrix (Fin S.n) (Fin S.n) S.R) (r : ℕ)
  (g : Fin r → S.R) (c : Fin S.n → Fin r → S.R), J = N.det ∧ (∀ s, g s ∈ S.I) ∧ ∀ b i,
    δ * pderiv i (S.F (.inl b)) - Sum.elim (fun a => N a b) (fun _ => 0) i - ∑ s, c b s * pderiv i (g s) ∈ S.I
theorem w495097 {k : Type} [Field k] {n M : ℕ} (c : MvPolynomial (Fin n) k) (j' : Fin M) :
    pderiv (Sum.inr j') ((rename Sum.inl : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n ⊕ Fin M) k) c) = 0 := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, hp, rename_X, pderiv_X]
    simp [Pi.single_apply]

theorem w301012 {k : Type} [Field k] {n M : ℕ} (χ : Polynomial (MvPolynomial (Fin n) k)) (j j' : Fin M) :
    pderiv (Sum.inr j') (χ.eval₂ (rename Sum.inl : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n ⊕ Fin M) k).toRingHom
      (X (Sum.inr j))) = if j = j' then (Polynomial.derivative χ).eval₂
        (rename Sum.inl : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n ⊕ Fin M) k).toRingHom (X (Sum.inr j)) else 0 := by
  induction χ using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.eval₂_add, map_add, hp, hq, Polynomial.derivative_add, Polynomial.eval₂_add]
    split_ifs <;> simp
  | monomial m c =>
    rw [Polynomial.eval₂_monomial, Derivation.leibniz]
    have h0 := w495097 (M := M) c j'
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h0 ⊢
    rw [h0, smul_zero, add_zero, Derivation.leibniz_pow, pderiv_X, Polynomial.derivative_monomial,
      Polynomial.eval₂_monomial]
    split_ifs with h
    · subst h
      simp only [Pi.single_eq_same, smul_eq_mul, mul_one, RingHom.coe_coe, map_mul, map_natCast]
      ring
    · simp [Pi.single_apply, Ne.symm h]

theorem w808049 {k : Type} [Field k] [CharZero k] (S : w593071 k) (j : Fin S.M) :
    ∃ χ : Polynomial (MvPolynomial (Fin S.n) k),
      χ.eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom (X (Sum.inr j)) ∈ S.I ∧
      (Polynomial.derivative χ).eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
        (X (Sum.inr j)) ∉ S.I := by
  classical
  have hex : ∃ m : ℕ, ∃ χ : Polynomial (MvPolynomial (Fin S.n) k), χ ≠ 0 ∧ χ.natDegree = m ∧
      χ.eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom (X (Sum.inr j)) ∈ S.I := by
    obtain ⟨χ, hm, h⟩ := S.integral j
    exact ⟨_, χ, hm.ne_zero, rfl, h⟩
  obtain ⟨χ, w713276, w795580, hmem⟩ := Nat.find_spec hex
  refine ⟨χ, hmem, fun hd => ?_⟩
  by_cases h0 : χ.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C] at hmem
    have hc := S.indep _ hmem
    apply w713276
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
  · have w994962 : Polynomial.derivative χ ≠ 0 := by
      intro h
      exact h0 (Polynomial.derivative_eq_zero.mp h)
    have hlt := Polynomial.natDegree_derivative_lt h0
    have w159613 := Nat.find_min' hex ⟨_, w994962, rfl, hd⟩
    omega

theorem w552477 {κ σ K : Type} [CommRing κ] [Fintype σ] [CommRing K] [Algebra κ K]
    (D : Derivation κ K K) (y : σ → K) (P : MvPolynomial σ κ) :
    D (aeval y P) = ∑ i, aeval y (pderiv i P) * D (y i) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, map_add, pderiv_X, Pi.single_apply]
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      map_one, map_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    · rw [Finset.sum_eq_single n]
      · simp [pderiv_X]
      · intro b _ hb
        simp [pderiv_X, Pi.single_apply, Ne.symm hb]
      · simp
    · exact Finset.sum_congr rfl fun i _ => by ring

theorem w625180 {κ K : Type} [CommRing κ] [Field K] [Algebra κ K]
    (D : Derivation κ K K) (T : Subring K) (hT : ∀ a ∈ T, D a = 0) (x : K) (p : Polynomial T) :
    D (Polynomial.aeval x p) = Polynomial.aeval x (Polynomial.derivative p) * D x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, add_mul]
  | monomial n a =>
    have ha : D (algebraMap T K a) = 0 := hT _ a.2
    rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, ha]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero, map_mul, map_natCast]
    ring

theorem w776720 {κ K : Type} [CommRing κ] [Field K] [CharZero K] [Algebra κ K]
    (D : Derivation κ K K) (T : Subring K) (hT : ∀ a ∈ T, D a = 0) {x : K} (hx : IsIntegral T x) : D x = 0 := by
  have : CharZero T := ⟨fun a b h => by
    have := congrArg (fun z : T => (z : K)) h
    simpa using this⟩
  have hex : ∃ m : ℕ, ∃ p : Polynomial T, p ≠ 0 ∧ p.natDegree = m ∧ Polynomial.aeval x p = 0 := by
    obtain ⟨p, hm, hp⟩ := hx
    exact ⟨_, p, hm.ne_zero, rfl, hp⟩
  classical
  obtain ⟨p, hp0, hpd, hpx⟩ := Nat.find_spec hex
  by_contra hD
  have h1 := w625180 D T hT x p
  rw [hpx, map_zero] at h1
  have h2 : Polynomial.aeval x (Polynomial.derivative p) = 0 := by
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact h
    · exact absurd h hD
  have w795580 : p.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hpx hp0
    simp only [Polynomial.aeval_C, Polynomial.algebraMap_apply] at hpx
    have : p.coeff 0 = 0 := by
      have : ((p.coeff 0 : T) : K) = 0 := hpx
      exact_mod_cast this
    exact hp0 (by rw [this, map_zero])
  have w579870 : Polynomial.derivative p ≠ 0 := by
    intro h
    exact w795580 (Polynomial.derivative_eq_zero.mp h)
  have hlt : (Polynomial.derivative p).natDegree < p.natDegree := Polynomial.natDegree_derivative_lt w795580
  have := Nat.find_min' hex ⟨_, w579870, rfl, h2⟩
  omega

theorem w801216 {k : Type} [Field k] (S : w593071 k) {K : Type} [Field K] [Algebra k K] (y : S.ι → K)
    (hy : S.w662836 y) (a : Fin S.n) : IsIntegral (Subring.closure (Set.range (fun b => aeval y (S.F (.inl b))) ∪
      Set.range (algebraMap k K))) (y (.inl a)) := by
  by_contra w713276
  have hmem : y (.inl a) ∉ (integralClosure (Subring.closure (Set.range (fun b => aeval y (S.F (.inl b))) ∪
      Set.range (algebraMap k K))) K).toSubring := fun h => w713276 h
  rw [← iInf_valuationSubring_superset, Subring.mem_iInf] at hmem
  push Not at hmem
  obtain ⟨⟨O, hs⟩, hO⟩ := hmem
  have w960237 : Over k O := fun c => hs (Or.inr ⟨c, rfl⟩)
  have hp := S.pole K y O w960237 hy
  have hL : w874281 O (fun i => aeval y (S.F (.inl i))) ≤ 1 :=
    Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (hs (Or.inl ⟨i, rfl⟩))
  have h1 : 1 < O.valuation (y (.inl a)) := by
    rw [← not_le, O.valuation_le_one_iff]; exact hO
  have h2 : O.valuation (y (.inl a)) ≤ w874281 O (fun i => y (.inl i)) :=
    Finset.le_sup (f := fun i => O.valuation (y (.inl i))) (Finset.mem_univ a)
  have h3 : 1 < max 1 (w874281 O (fun i => y (.inl i))) := lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (le_max_right _ _)
  have h4 : 1 < max 1 (w874281 O (fun i => y (.inl i))) ^ S.d := one_lt_pow₀ h3 (by have := S.two_le; omega)
  rw [← hp, max_eq_left hL] at h4
  exact lt_irrefl _ h4

theorem w303386 {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    [Algebra (MvPolynomial (Fin n) k) K] [IsScalarTower k (MvPolynomial (Fin n) k) K]
    [Algebra.FormallyEtale (MvPolynomial (Fin n) k) K] (a : Fin n) :
    ∃ D : Derivation k K K, ∀ b, D (algebraMap (MvPolynomial (Fin n) k) K (X b)) = if b = a then 1 else 0 := by
  let d : Derivation k (MvPolynomial (Fin n) k) K := MvPolynomial.mkDerivation k (fun b => if b = a then (1 : K) else 0)
  let L : Ω[K⁄k] →ₗ[K] K := (d.liftKaehlerDifferential.liftBaseChange K).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (MvPolynomial (Fin n) k) K).symm.toLinearMap
  refine ⟨L.compDer (KaehlerDifferential.D k K), fun b => ?_⟩
  show L (KaehlerDifferential.D k K (algebraMap (MvPolynomial (Fin n) k) K (X b))) = _
  simp only [L, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul, one_smul,
    Derivation.liftKaehlerDifferential_comp_D, d, MvPolynomial.mkDerivation_X]

theorem w727977 {P A K : Type} [CommRing P] [IsDomain P] [CommRing A] [IsDomain A] [Field K]
    [Algebra P A] [Algebra A K] [IsFractionRing A K] [Algebra P K] [IsScalarTower P A K] [Algebra.IsIntegral P A]
    [CharZero K] (hinj : Function.Injective (algebraMap P A)) : Algebra.FormallyEtale P K := by
  have w376249 : Function.Injective (algebraMap P K) := by
    rw [IsScalarTower.algebraMap_eq P A K]
    exact (IsFractionRing.injective A K).comp hinj
  haveI : FaithfulSMul P K := (faithfulSMul_iff_algebraMap_injective P K).mpr w376249
  letI := FractionRing.liftAlgebra P K
  haveI := FractionRing.isScalarTower_liftAlgebra P K
  haveI : Algebra.IsAlgebraic (FractionRing P) K := isAlgebraic_of_isFractionRing P A (FractionRing P) K
  haveI : CharZero (FractionRing P) := (algebraMap (FractionRing P) K).charZero
  haveI : Algebra.IsSeparable (FractionRing P) K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  haveI : Algebra.FormallyEtale (FractionRing P) K := Algebra.FormallyEtale.of_isSeparable _ _
  haveI : Algebra.FormallyEtale P (FractionRing P) := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  exact Algebra.FormallyEtale.comp P (FractionRing P) K

theorem w685840 {k : Type} [Field k] [CharZero k] (S : w593071 k)
    [Algebra (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I)]
    (hρ : ∀ p, algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) p = Ideal.Quotient.mk S.I (rename Sum.inl p)) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
    (y : S.ι → K), S.v893965 y ∧ ∀ a : Fin S.n, ∃ D : Derivation k K K, ∀ b, D (y (.inl b)) = if b = a then 1 else 0 := by
  have : S.I.IsPrime := S.prime
  letI : SMul (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) := Algebra.toSMul
  let y : S.ι → FractionRing (S.R ⧸ S.I) := fun i => algebraMap (S.R ⧸ S.I) _ (Ideal.Quotient.mk S.I (X i))
  have w000881 : ∀ Q : S.R, aeval y Q = algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) (Ideal.Quotient.mk S.I Q) := by
    intro Q
    have h1 : (aeval y : S.R →ₐ[k] FractionRing (S.R ⧸ S.I)) =
        (IsScalarTower.toAlgHom k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).comp (Ideal.Quotient.mkₐ k S.I) := by
      ext i; simp [y]
    rw [h1]; rfl
  have hmem : ∀ Q : S.R, aeval y Q = 0 ↔ Q ∈ S.I := by
    intro Q
    rw [w000881, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨FractionRing (S.R ⧸ S.I), inferInstance, inferInstance, y, ?_, ?_⟩
  · ext Q
    simp only [w593071.v893965, w001567, RingHom.mem_ker]
    exact hmem Q
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I)) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    rw [hρ, Ideal.Quotient.eq_zero_iff_mem] at hp
    exact S.indep p hp
  haveI : IsScalarTower k (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [hρ, MvPolynomial.algebraMap_eq, rename_C]; rfl)
  letI : Algebra (MvPolynomial (Fin S.n) k) (FractionRing (S.R ⧸ S.I)) :=
    ((algebraMap (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))).comp
      (algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I))).toAlgebra
  letI : SMul (MvPolynomial (Fin S.n) k) (FractionRing (S.R ⧸ S.I)) := Algebra.toSMul
  haveI : IsScalarTower (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower k (MvPolynomial (Fin S.n) k) (FractionRing (S.R ⧸ S.I)) :=
    IsScalarTower.of_algebraMap_eq (fun c => by
      change _ = algebraMap (S.R ⧸ S.I) _ (algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (algebraMap k _ c))
      rw [← IsScalarTower.algebraMap_apply k (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I),
        ← IsScalarTower.algebraMap_apply k (S.R ⧸ S.I) (FractionRing (S.R ⧸ S.I))])
  haveI : Algebra.IsIntegral (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) := by
    constructor
    intro q
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective q
    induction Q using MvPolynomial.induction_on with
    | C c =>
      have : Ideal.Quotient.mk S.I (C c) = algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (C c) := by
        rw [hρ, rename_C]
      rw [this]; exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]
      refine hp.mul ?_
      rcases i with b | j
      · have : Ideal.Quotient.mk S.I (X (Sum.inl b)) = algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (X b) := by
          rw [hρ, rename_X]
        rw [this]; exact isIntegral_algebraMap
      · obtain ⟨χ, hm, hχ⟩ := S.integral j
        refine ⟨χ, hm, ?_⟩
        rw [← Ideal.Quotient.eq_zero_iff_mem] at hχ
        rw [← hχ, Polynomial.hom_eval₂]
        congr 1
        ext p <;> simp only [RingHom.comp_apply, hρ] <;> rfl
  haveI : CharZero (FractionRing (S.R ⧸ S.I)) :=
    charZero_of_injective_algebraMap (algebraMap k (FractionRing (S.R ⧸ S.I))).injective
  haveI : Algebra.FormallyEtale (MvPolynomial (Fin S.n) k) (FractionRing (S.R ⧸ S.I)) :=
    w727977 hinj
  intro a
  obtain ⟨D, hD⟩ := w303386 (K := FractionRing (S.R ⧸ S.I)) (k := k) a
  refine ⟨D, fun b => ?_⟩
  rw [← hD b]
  change _ = D (algebraMap (S.R ⧸ S.I) _ (algebraMap (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) (X b)))
  rw [hρ, rename_X]

theorem w758930 {k : Type} [Field k] [CharZero k] (S : w593071 k) : ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
    (y : S.ι → K), S.v893965 y ∧ ∀ a : Fin S.n, ∃ D : Derivation k K K, ∀ b, D (y (.inl b)) = if b = a then 1 else 0 := by
  letI : Algebra (MvPolynomial (Fin S.n) k) (S.R ⧸ S.I) :=
    ((Ideal.Quotient.mkₐ k S.I).comp (rename Sum.inl)).toRingHom.toAlgebra
  exact w685840 S (fun _ => rfl)

theorem w911838 {k : Type} [Field k] (S : w593071 k) {K : Type} [Field K] [CharZero K] [Algebra k K]
    (y : S.ι → K) (hy : S.w662836 y) (D : Fin S.n → Derivation k K K)
    (hD : ∀ a b, D a (y (.inl b)) = if b = a then 1 else 0) :
    (Matrix.of fun a b => D a (aeval y (S.F (.inl b)))).det ≠ 0 := by
  intro h0
  obtain ⟨v, w961853, w573381⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  let D' : Derivation k K K := ∑ a, v a • D a
  have hD' : ∀ x, D' x = ∑ a, v a * D a x := by
    intro x
    simp only [D', _root_.sum_apply, Derivation.smul_apply, smul_eq_mul]
  have hz : ∀ b, D' (aeval y (S.F (.inl b))) = 0 := by
    intro b
    have := congrFun w573381 b
    rw [hD']
    simpa [Matrix.vecMul, dotProduct] using this
  have hT : ∀ x ∈ Subring.closure (Set.range (fun b => aeval y (S.F (.inl b))) ∪
      Set.range (algebraMap k K)), D' x = 0 := by
    intro x hx
    induction hx using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨b, rfl⟩ | ⟨c, rfl⟩
      · exact hz b
      · exact D'.map_algebraMap c
    | zero => exact D'.map_zero
    | one => exact D'.map_one_eq_zero
    | add x z _ _ hx hz => rw [D'.map_add, hx, hz, add_zero]
    | neg x _ hx => rw [D'.map_neg, hx, neg_zero]
    | mul x z _ _ hx hz => rw [D'.leibniz, hx, hz, smul_zero, smul_zero, add_zero]
  apply w961853
  funext a'
  have h1 := w776720 D' _ hT (w801216 S y hy a')
  rw [hD'] at h1
  simpa [hD] using h1

theorem w428790 {k : Type} [Field k] (S : w593071 k) {K : Type} [Field K] [Algebra k K]
    (y : S.ι → K) (hy : S.w662836 y) (D : Derivation k K K) (a : Fin S.n)
    (hD : ∀ b, D (y (.inl b)) = if b = a then 1 else 0) (δ : S.R) (N : Matrix (Fin S.n) (Fin S.n) S.R) (r : ℕ)
    (g : Fin r → S.R) (c : Fin S.n → Fin r → S.R) (hg : ∀ s, g s ∈ S.I)
    (h : ∀ b i, δ * pderiv i (S.F (.inl b)) - Sum.elim (fun a => N a b) (fun _ => 0) i -
      ∑ s, c b s * pderiv i (g s) ∈ S.I) (b : Fin S.n) :
    aeval y (N a b) = aeval y δ * D (aeval y (S.F (.inl b))) := by
  have hz : ∀ P ∈ S.I, aeval y P = 0 := fun P hP => hy hP
  have hgs : ∀ s, ∑ i, aeval y (pderiv i (g s)) * D (y i) = 0 := by
    intro s
    rw [← w552477, hz _ (hg s), D.map_zero]
  have hi : ∀ i, aeval y δ * aeval y (pderiv i (S.F (.inl b))) =
      aeval y (Sum.elim (fun a => N a b) (fun _ => 0) i) + ∑ s, aeval y (c b s) * aeval y (pderiv i (g s)) := by
    intro i
    have := hz _ (h b i)
    simp only [map_sub, map_mul, map_sum] at this
    linear_combination this
  rw [w552477, Finset.mul_sum]
  have : ∑ i, aeval y δ * (aeval y (pderiv i (S.F (.inl b))) * D (y i)) =
      ∑ i, aeval y (Sum.elim (fun a => N a b) (fun _ => 0) i) * D (y i) +
        ∑ s, aeval y (c b s) * ∑ i, aeval y (pderiv i (g s)) * D (y i) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun s i => aeval y (c b s) * (aeval y (pderiv i (g s)) * D (y i))), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, hi i, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [this]
  simp only [hgs, mul_zero, Finset.sum_const_zero, add_zero, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    map_zero, zero_mul, hD, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem w617248 [CharZero k] (S : w593071 k) : ∃ δ J, w510074 S δ J := by
  obtain ⟨K, _, _, y, hy, hD⟩ := w758930 S
  choose D hD using hD
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  choose χ w366450 w827054 using w808049 S
  let g : Fin S.M → S.R := fun j =>
    (χ j).eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom (X (Sum.inr j))
  let e : Fin S.M → S.R := fun j =>
    (Polynomial.derivative (χ j)).eval₂ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom
      (X (Sum.inr j))
  let δ : S.R := ∏ j, e j
  let c : Fin S.n → Fin S.M → S.R := fun b j =>
    (∏ j' ∈ Finset.univ.erase j, e j') * pderiv (Sum.inr j) (S.F (Sum.inl b))
  let N : Matrix (Fin S.n) (Fin S.n) S.R := Matrix.of fun a b =>
    δ * pderiv (Sum.inl a) (S.F (Sum.inl b)) - ∑ j, c b j * pderiv (Sum.inl a) (g j)
  have hprime := S.prime
  have hδ : δ ∉ S.I := by
    intro h
    obtain ⟨j, _, hj⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact w827054 j hj
  have hcong : ∀ b i, δ * pderiv i (S.F (.inl b)) - Sum.elim (fun a => N a b) (fun _ => 0) i -
      ∑ s, c b s * pderiv i (g s) ∈ S.I := by
    intro b i
    rcases i with a | j'
    · simp only [Sum.elim_inl, N, Matrix.of_apply, sub_sub_cancel, sub_self]
      exact S.I.zero_mem
    · have hpd : ∀ j, pderiv (Sum.inr j') (g j) = if j = j' then e j else 0 :=
        fun j => w301012 (χ j) j j'
      simp only [Sum.elim_inr, sub_zero, hpd, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have : δ = (∏ j'' ∈ Finset.univ.erase j', e j'') * e j' := (Finset.prod_erase_mul _ _ (Finset.mem_univ j')).symm
      have h0 : δ * pderiv (Sum.inr j') (S.F (Sum.inl b)) - c b j' * e j' = 0 := by
        simp only [c]; rw [this]; ring
      rw [h0]; exact S.I.zero_mem
  have w249795 : ∀ s, g s ∈ S.I := w366450
  refine ⟨δ, N.det, hδ, ?_, N, S.M, g, c, rfl, w249795, hcong⟩
  have hyI : ∀ P, P ∈ S.I ↔ aeval y P = 0 := by
    intro P
    rw [← hy]
    rfl
  rw [hyI]
  have w428092 : (aeval y : S.R →ₐ[k] K).toRingHom.mapMatrix N =
      aeval y δ • Matrix.of fun a b => D a (aeval y (S.F (.inl b))) := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact w428790 S y (le_of_eq hy.symm) (D a) a (hD a) δ N S.M g c w249795 hcong b
  have w557112 := RingHom.map_det (aeval y : S.R →ₐ[k] K).toRingHom N
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at w557112
  rw [w557112]
  simp only [AlgHom.toRingHom_eq_coe] at w428092
  rw [w428092, Matrix.det_smul]
  refine mul_ne_zero (pow_ne_zero _ ?_) (w911838 S y (le_of_eq hy.symm) D hD)
  exact fun h => hδ ((hyI δ).mpr h)
def w892023 (O : ValuationSubring Ω) (E : Set Ω) (β : Ω) : Prop := β ∈ E ∧ β ≠ 0 ∧ O.valuation β < 1 ∧
  ∀ a ∈ E, a ≠ 0 → ∃ n : ℤ, O.valuation a = O.valuation β ^ n
variable {S : w593071 k} {δ J : S.R} {y y' : S.ι → Ω} {O : ValuationSubring Ω} {D D' : Ideal S.R}
theorem w128596 {K : Type} [Field K] (A : ValuationSubring K) (x : K) :
    A.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ A := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, false_or]
    rw [← ValuationSubring.valuation_le_one_iff, not_le, A.valuation.one_lt_val_iff (inv_ne_zero hx), inv_inv]

theorem w326617 {K L : Type} [Field K] [Field L] (f : K →+* L) (A : ValuationSubring L) (x : K) :
    (A.comap f).valuation x < 1 ↔ A.valuation (f x) < 1 := by
  rw [w128596, w128596, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem w738359 {K : Type} [Field K] (A : ValuationSubring K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h1 : a / b ∈ A) (h2 : b / a ∈ A) : A.valuation a = A.valuation b := by
  rw [← ValuationSubring.valuation_le_one_iff, map_div₀] at h1 h2
  have ha' : A.valuation a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have hb' : A.valuation b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  exact le_antisymm ((div_le_one₀ (zero_lt_iff.2 hb')).1 h1) ((div_le_one₀ (zero_lt_iff.2 ha')).1 h2)

theorem w542986 {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] (s : ι → Ω) :
    adjoin k (Set.range fun a => (⟨s a, subset_adjoin _ _ ⟨a, rfl⟩⟩ : adjoin k (Set.range s))) = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro ⟨x, hx⟩ -
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact subset_adjoin _ _ ⟨a, rfl⟩
  | algebraMap c => exact _root_.algebraMap_mem _ c
  | add x y hx hy ihx ihy => exact add_mem ihx ihy
  | inv x hx ih => exact inv_mem ih
  | mul x y hx hy ihx ihy => exact mul_mem ihx ihy

theorem w737534 {k E : Type} [Field k] [Field E] [Algebra k E] (L : IntermediateField k E) (h : L = ⊤) :
    FiniteDimensional L E := by
  subst h
  exact Module.finite_of_finrank_eq_succ IntermediateField.finrank_top

open IntermediateField.algebraAdjoinAdjoin in
theorem w766758 {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {n : ℕ} (s : Fin n → Ω)
    (hs : AlgebraicIndependent k s) : Algebra.trdeg k (adjoin k (Set.range s)) = n := by
  have h1 := trdeg_add_eq (A := adjoin k (Set.range s)) k (Algebra.adjoin k (Set.range s))
  rw [trdeg_eq_zero (R := Algebra.adjoin k (Set.range s)) (A := adjoin k (Set.range s)), add_zero] at h1
  rw [← h1, ← hs.aevalEquiv.trdeg_eq, MvPolynomial.trdeg_of_isDomain]
  simp
theorem w481601 {k : Type} [Field k] (S : w593071 k) (D : Ideal S.R) (hD : D.IsPrime) (hI : S.I ≤ D) :
    Algebra.trdeg k (MvPolynomial (Fin S.n) k ⧸ RingHom.ker
      (aeval (fun a => Ideal.Quotient.mk D (X (Sum.inl a) : S.R)) : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)) =
      Algebra.trdeg k (S.R ⧸ D) := by
  set f : Fin S.n → S.R ⧸ D := fun a => Ideal.Quotient.mk D (X (Sum.inl a)) with hf
  set A := Algebra.adjoin k (Set.range f) with hA
  have e1 : Algebra.trdeg k (MvPolynomial (Fin S.n) k ⧸
      RingHom.ker (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)) = Algebra.trdeg k A :=
    ((Ideal.quotientKerEquivRange (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval k f).symm)).trdeg_eq
  rw [e1]
  have : IsDomain (S.R ⧸ D) := Ideal.Quotient.isDomain D
  have : FaithfulSMul k A := (faithfulSMul_iff_algebraMap_injective k A).mpr (algebraMap k A).injective
  have : FaithfulSMul A (S.R ⧸ D) := (faithfulSMul_iff_algebraMap_injective A _).mpr Subtype.val_injective
  let g : MvPolynomial (Fin S.n) k →+* A :=
    (aeval fun a => (⟨f a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : A)).toRingHom
  have hg : (algebraMap A (S.R ⧸ D)).comp g =
      (Ideal.Quotient.mk D).comp (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] S.R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [g]
      rfl
    · intro a
      simp [g, f]
  have hx : ∀ i : S.ι, IsIntegral A (Ideal.Quotient.mk D (X i : S.R)) := by
    rintro (a | j)
    · show IsIntegral A (algebraMap A (S.R ⧸ D) ⟨f a, Algebra.subset_adjoin ⟨a, rfl⟩⟩)
      exact isIntegral_algebraMap
    · obtain ⟨χ, hm, hχ⟩ := S.integral j
      refine ⟨χ.map g, hm.map g, ?_⟩
      rw [Polynomial.eval₂_map, hg, ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
      exact hI hχ
  have : Algebra.IsIntegral A (S.R ⧸ D) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction P using MvPolynomial.induction_on with
    | C c =>
      have : Ideal.Quotient.mk D (C c : S.R) = algebraMap A (S.R ⧸ D) (algebraMap k A c) := rfl
      rw [this]
      exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp => rw [map_mul]; exact hp.mul (hx i)
  have h2 := trdeg_add_eq k A (A := S.R ⧸ D)
  rw [trdeg_eq_zero (R := A) (A := S.R ⧸ D), add_zero] at h2
  exact h2
theorem w097992 (hy : S.v893965 y) (hD : S.v445937 D) (hc : w082618 O y D) :
    ∃ β, w892023 O (adjoin k (Set.range fun a => y (.inl a))) β := by
  set s : Fin S.n → Ω := fun a => y (.inl a) with hs
  set E := adjoin k (Set.range s) with hE
  set t : Fin S.n → E := fun a => ⟨s a, subset_adjoin _ _ ⟨a, rfl⟩⟩ with ht
  have : FiniteDimensional (adjoin k (Set.range t)) E := w737534 _ (w542986 s)
  set O' := O.comap (algebraMap E Ω) with w494166
  set f : Fin S.n → S.R ⧸ D := fun a => Ideal.Quotient.mk D (X (Sum.inl a)) with hf
  have w441061 : ∀ P, P ∈ RingHom.ker (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D) ↔
      rename Sum.inl P ∈ D := by
    intro P
    have : (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D) = (Ideal.Quotient.mkₐ k D).comp (rename Sum.inl) :=
      MvPolynomial.algHom_ext fun a => by simp [f]
    rw [RingHom.mem_ker, this, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  have hcoe : ∀ P : MvPolynomial (Fin S.n) k, algebraMap E Ω (aeval t P) = aeval s P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, aeval_X]; rfl
  have w829029 : w082618 O' t (RingHom.ker (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)) := by
    refine ⟨fun c => ?_, fun i => ?_, fun P => ?_⟩
    · rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
      exact hc.1 c
    · rw [ValuationSubring.mem_comap]
      exact hc.2.1 (.inl i)
    · rw [w441061, hc.2.2, aeval_rename, w326617, hcoe]
      exact Iff.rfl
  have hind : AlgebraicIndependent k s := by
    rw [algebraicIndependent_iff]
    intro P hP
    have h1 : rename Sum.inl P ∈ w001567 k y := by
      rw [w001567, RingHom.mem_ker, aeval_rename]
      exact hP
    rw [hy] at h1
    exact S.indep P h1
  have w592256 : Algebra.trdeg k (MvPolynomial (Fin S.n) k ⧸
      RingHom.ker (aeval f : MvPolynomial (Fin S.n) k →ₐ[k] S.R ⧸ D)) + 1 = Algebra.trdeg k E := by
    rw [w481601 S D hD.1 hD.2.1, hD.2.2, w766758 s hind]
  obtain ⟨v, w573381, -⟩ := w923763 t O' _ w829029 w592256
  have hmem : ∀ x : E, x ∈ O' ↔ v.w961495 x 0 := by
    intro x
    rw [← w573381, w877358.w000389]
    exact Iff.rfl
  have hu : (v.w405995 : E) ≠ 0 := v.w366030
  refine ⟨algebraMap E Ω v.w405995, v.w405995.2, (map_ne_zero _).2 hu, ?_, ?_⟩
  · rw [← w326617 (algebraMap E Ω) O, w128596]
    right
    rw [hmem, v.v364476 (inv_ne_zero hu), w877358.w926864, w877358.w732602]
    norm_num
  · intro a ha ha0
    set a' : E := ⟨a, ha⟩
    have ha' : a' ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
    refine ⟨v.v121985 a', ?_⟩
    have hz : v.w405995 ^ v.v121985 a' ≠ 0 := zpow_ne_zero _ hu
    have key : ∀ b c : E, b ≠ 0 → c ≠ 0 → v.v121985 b = v.v121985 c → algebraMap E Ω b / algebraMap E Ω c ∈ O := by
      intro b c hb hc' h
      rw [← map_div₀, ← ValuationSubring.mem_comap, hmem, v.v364476 (div_ne_zero hb hc'), w877358.w620740 _ hb hc', h,
        sub_self]
    have w472461 : v.v121985 a' = v.v121985 (v.w405995 ^ v.v121985 a') := by rw [w877358.w674486, w877358.w732602, mul_one]
    rw [← map_zpow₀, ← map_zpow₀ (algebraMap E Ω)]
    show O.valuation (algebraMap E Ω a') = _
    exact w738359 O ((map_ne_zero _).2 ha') ((map_ne_zero _).2 hz) (key _ _ ha' hz w472461)
      (key _ _ hz ha' w472461.symm)
theorem w171721 {A B : Subalgebra k Ω} (h : A ≤ B) {x : Ω} (hx : IsIntegral A x) : IsIntegral B x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

theorem w614689 {n : ℕ} (t : Fin n → Ω) (P : MvPolynomial (Fin n) k) :
    aeval t P ∈ Algebra.adjoin k (Set.range t) := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨P, rfl⟩

theorem w424592 (S : w593071 k) (y : S.ι → Ω) (hy : S.v893965 y) :
    AlgebraicIndependent k (fun a => y (.inl a)) ∧
    (∀ i, IsIntegral (Algebra.adjoin k (Set.range fun a => y (.inl a))) (y i)) ∧
    0 < (adjoin k (Set.range fun a => y (.inl a))).relfinrank (S.w397363 y) := by
  set t : Fin S.n → Ω := fun a => y (.inl a) with ht
  have w500833 : (aeval y).comp (rename (Sum.inl : Fin S.n → S.ι)) = (aeval t : MvPolynomial (Fin S.n) k →ₐ[k] Ω) := by
    ext a; simp [ht]
  have hind : AlgebraicIndependent k t := by
    rw [algebraicIndependent_iff]
    intro P hP
    apply S.indep
    rw [← hy]
    change aeval y (rename Sum.inl P) = 0
    rw [← AlgHom.comp_apply, w500833]
    exact hP
  have hint : ∀ i, IsIntegral (Algebra.adjoin k (Set.range t)) (y i) := by
    rintro (a | j)
    · exact isIntegral_algebraMap (R := Algebra.adjoin k (Set.range t)) (A := Ω)
        (x := (⟨y (.inl a), Algebra.subset_adjoin ⟨a, rfl⟩⟩ : Algebra.adjoin k (Set.range t)))
    · obtain ⟨χ, hχ, w277272⟩ := S.integral j
      let φ : MvPolynomial (Fin S.n) k →ₐ[k] Algebra.adjoin k (Set.range t) :=
        (aeval t).codRestrict _ (w614689 t)
      refine ⟨χ.map φ.toRingHom, hχ.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have h0 : aeval y (χ.eval₂ (rename Sum.inl : _ →ₐ[k] _).toRingHom (X (Sum.inr j))) = 0 := by
        rw [← hy] at w277272
        exact w277272
      have h1 := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] MvPolynomial S.ι k).toRingHom
        (aeval y : MvPolynomial S.ι k →ₐ[k] Ω).toRingHom (X (Sum.inr j))
      have e : (algebraMap (Algebra.adjoin k (Set.range t)) Ω).comp φ.toRingHom =
          (aeval y : MvPolynomial S.ι k →ₐ[k] Ω).toRingHom.comp
            (rename Sum.inl : MvPolynomial (Fin S.n) k →ₐ[k] MvPolynomial S.ι k).toRingHom := by
        refine RingHom.ext fun P => ?_
        change aeval t P = aeval y (rename Sum.inl P)
        rw [← AlgHom.comp_apply, w500833]
      rw [e]
      have h2 : (aeval y : MvPolynomial S.ι k →ₐ[k] Ω).toRingHom (X (Sum.inr j)) = y (Sum.inr j) := by simp
      rw [← h2, ← h1]
      exact h0
  refine ⟨hind, hint, ?_⟩
  have hle : adjoin k (Set.range t) ≤ S.w397363 y :=
    adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact subset_adjoin k _ ⟨Sum.inl a, rfl⟩)
  rw [relfinrank_eq_finrank_of_le hle]
  have hE : extendScalars hle = adjoin (adjoin k (Set.range t)) (Set.range y) := extendScalars_adjoin hle
  have hfd : FiniteDimensional (adjoin k (Set.range t)) (adjoin (adjoin k (Set.range t)) (Set.range y)) := by
    apply finiteDimensional_adjoin
    rintro _ ⟨i, rfl⟩
    exact w171721 (algebra_adjoin_le_adjoin k _) (hint i)
  have : FiniteDimensional (adjoin k (Set.range t)) (extendScalars hle) := by rw [hE]; exact hfd
  exact Module.finrank_pos

theorem w346907 {K : Type} [Field K] [Algebra k K] {n : ℕ} (s : Fin n → K) (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K]
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank (adjoin k (Set.range s)) K < p) (v : w877358 k K)
    (w573381 : w764325 s v) (β : K) (hβ : β ∈ adjoin k (Set.range s)) (w814361 : β ≠ 0) (w195375 : v.val β < 1)
    (hgen : ∀ a ∈ adjoin k (Set.range s), a ≠ 0 → ∃ m : ℤ, v.val a = v.val β ^ m) :
    (∀ D : Fin n → Derivation k K K, w746031 v D → v.w961495 (v511422 D s) (v.v121985 β - 1)) ∧
      ∃ D : Fin n → Derivation k K K, w746031 v D ∧ v511422 D s ≠ 0 ∧ v.v121985 (v511422 D s) = v.v121985 β - 1 := by
  set E := adjoin k (Set.range s) with hE
  have hrk : 0 < v857391 E.val := by
    unfold v857391
    rw [IntermediateField.fieldRange_val]
    exact Module.finrank_pos
  obtain ⟨⟨v₀, e⟩, hL, -⟩ := w171239 E.val hrk v
  have hft := w983660 hs hp w573381 hL
  have he : 0 < e := hL.1
  have w472461 : v.v121985 β = e := by
    set a : E := v₀.w405995
    have ha0 : (a : K) ≠ 0 := fun h0 => v₀.w366030 (Subtype.ext h0)
    obtain ⟨m, hm⟩ := hgen (a : K) a.2 ha0
    have h1 : v.v121985 (a : K) = m * v.v121985 β := by
      rw [w877358.v121985, hm, WithZero.log_zpow, w877358.v121985, smul_eq_mul]
      ring
    have h2 : v.v121985 (a : K) = e * v₀.v121985 a := hL.2 a
    rw [w877358.w732602, mul_one] at h2
    set b : E := ⟨β, hβ⟩
    have h3 : v.v121985 β = e * v₀.v121985 b := hL.2 b
    have h4 : 1 ≤ v.v121985 β := by
      have := (v.w263539 (u := β)).2 w195375
      exact (v.v364476 w814361).1 this
    have w681963 : (0 : ℤ) < e := by exact_mod_cast he
    have h5 : 1 ≤ v₀.v121985 b := by
      by_contra hc
      push Not at hc
      have : (e : ℤ) * v₀.v121985 b ≤ 0 := by nlinarith
      omega
    have w911673 : (e : ℤ) * (m * v₀.v121985 b) = e * 1 := by
      linear_combination (-1 : ℤ) * h1 + h2 - m * h3
    have h7 : m * v₀.v121985 b = 1 := mul_left_cancel₀ (ne_of_gt w681963) w911673
    have w376869 : v₀.v121985 b = 1 := Int.eq_one_of_mul_eq_one_left (by omega) h7
    rw [h3, w376869, mul_one]
  rw [w472461]
  exact hft

theorem w808441 {K : Type} [Field K] [Algebra k K] (v : w877358 k K) {a : K} (h : a ∈ w770264 v) :
    v040221 v a = IsLocalRing.residue (w770264 v) ⟨a, h⟩ := by
  unfold v040221; rw [dite_cond_eq_true (eq_true h)]

theorem w498802 {K ι : Type} [Field K] [Algebra k K] (v : w877358 k K) (x : ι → K)
    (hx : ∀ i, x i ∈ w770264 v) (P : MvPolynomial ι k) :
    ∃ h : aeval x P ∈ w770264 v, v040221 v (aeval x P) = aeval (fun i => v040221 v (x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h0 : aeval x (C c : MvPolynomial ι k) ∈ w770264 v := by simpa using w509576 v c
    refine ⟨h0, ?_⟩
    rw [w808441 v h0]
    simp only [aeval_C]
    rfl
  | add p q hp hq =>
    obtain ⟨h1, e1⟩ := hp
    obtain ⟨h2, e2⟩ := hq
    have h3 : aeval x (p + q) ∈ w770264 v := by rw [map_add]; exact add_mem h1 h2
    refine ⟨h3, ?_⟩
    rw [w808441 v h3, map_add (aeval fun i => v040221 v (x i)), ← e1, ← e2,
      w808441 v h1, w808441 v h2, ← map_add]
    congr 1
    ext
    simp
  | mul_X p i hp =>
    obtain ⟨h1, e1⟩ := hp
    have h3 : aeval x (p * X i) ∈ w770264 v := by rw [map_mul, aeval_X]; exact mul_mem h1 (hx i)
    refine ⟨h3, ?_⟩
    rw [w808441 v h3, map_mul (aeval fun i => v040221 v (x i)), ← e1, aeval_X,
      w808441 v h1, w808441 v (hx i), ← map_mul]
    congr 1
    ext
    simp

theorem w818548 {L : Type} [Field L] [Algebra k L] (S T : Set L) (hST : S ⊆ adjoin k T)
    (hT : ∀ t ∈ T, IsAlgebraic (adjoin k S) t) : v159054 k S = v159054 k T := by
  have hAB : adjoin k S ≤ adjoin k T := adjoin_le_iff.2 hST
  have hle : adjoin k T ≤ (algebraicClosure (adjoin k S) L).restrictScalars k :=
    adjoin_le_iff.2 fun t ht => (mem_algebraicClosure_iff).2 (hT t ht)
  have halg : Algebra.IsAlgebraic (adjoin k S) (extendScalars hAB) :=
    ⟨fun x => (IntermediateField.isAlgebraic_iff).2 ((mem_algebraicClosure_iff).1 (hle x.2))⟩
  have : FaithfulSMul (adjoin k S) (extendScalars hAB) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have w081924 := trdeg_add_eq k (adjoin k S) (A := extendScalars hAB)
  have h0 : Algebra.trdeg (adjoin k S) (extendScalars hAB) = 0 := trdeg_eq_zero
  rw [h0, add_zero] at w081924
  unfold v159054
  rw [w081924]
  exact AlgEquiv.trdeg_eq
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }

theorem w944554 {K ι' : Type} [Field K] [Algebra k K] (v : w877358 k K) (s : ι' → K)
    (hs0 : ∀ i, s i ∈ w770264 v) (x : K) (hx0 : x ∈ w770264 v) (hx : IsIntegral (Algebra.adjoin k (Set.range s)) x) :
    IsIntegral (adjoin k (Set.range fun i => v040221 v (s i))) (v040221 v x) := by
  set w669257 := Algebra.adjoin k (Set.range s) with w918735
  have w221876 : ∀ c : w669257, ∃ h : (c : K) ∈ w770264 v, v040221 v c ∈ adjoin k (Set.range fun i => v040221 v (s i)) := by
    intro c
    have hc : (c : K) ∈ Algebra.adjoin k (Set.range s) := c.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hc
    obtain ⟨P, hP⟩ := hc
    change aeval s P = (c : K) at hP
    obtain ⟨h1, h2⟩ := w498802 v s hs0 P
    rw [hP] at h1 h2
    refine ⟨h1, ?_⟩
    rw [h2]
    exact IntermediateField.algebra_adjoin_le_adjoin k _
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  let j : w669257 →+* w770264 v :=
    { toFun := fun c => ⟨c, (w221876 c).1⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let φ : w669257 →+* IsLocalRing.ResidueField (w770264 v) := (IsLocalRing.residue (w770264 v)).comp j
  have hφ : ∀ c, φ c ∈ adjoin k (Set.range fun i => v040221 v (s i)) := by
    intro c
    obtain ⟨h1, h2⟩ := w221876 c
    rw [w808441 v h1] at h2
    exact h2
  let ψ := φ.codRestrict (adjoin k (Set.range fun i => v040221 v (s i))) hφ
  obtain ⟨p, w527694, hp⟩ := hx
  refine ⟨p.map ψ, w527694.map ψ, ?_⟩
  have hj : (p.eval₂ j ⟨x, hx0⟩ : w770264 v) = 0 := by
    apply Subtype.ext
    have := Polynomial.hom_eval₂ p j (w770264 v).subtype ⟨x, hx0⟩
    have e : (w770264 v).subtype.comp j = algebraMap w669257 K := rfl
    rw [e] at this
    exact this.trans hp
  rw [Polynomial.eval₂_map, w808441 v hx0]
  have e1 : (algebraMap (adjoin k (Set.range fun i => v040221 v (s i))) (v949032 v)).comp ψ =
      (IsLocalRing.residue (w770264 v)).comp j := rfl
  rw [e1, ← Polynomial.hom_eval₂, hj, map_zero]

theorem w579126 {K ι ι' : Type} [Field K] [Algebra k K] [Fintype ι] [Fintype ι'] (y : ι → K)
    (s : ι' → K) (v : w877358 k K) (w573381 : w764325 y v) (hs : ∀ i, s i ∈ Algebra.adjoin k (Set.range y))
    (hy : ∀ i, IsIntegral (Algebra.adjoin k (Set.range s)) (y i)) : w764325 s v := by
  obtain ⟨hyv, w592256⟩ := w573381
  have w350410 : ∀ g : K, v.w961495 g 0 ↔ g ∈ w770264 v := fun g =>
    (w877358.w000389 v).trans (Valuation.mem_valuationSubring_iff _ _).symm
  have hy0 : ∀ i, y i ∈ w770264 v := fun i => (w350410 _).1 (hyv i)
  have hsP : ∀ i, ∃ P : MvPolynomial ι k, aeval y P = s i := fun i => by
    have := hs i
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  choose P hP using hsP
  have hs0 : ∀ i, s i ∈ w770264 v := fun i => by
    obtain ⟨h1, _⟩ := w498802 v y hy0 (P i)
    rwa [hP i] at h1
  have hsr : ∀ i, v040221 v (s i) = aeval (fun j => v040221 v (y j)) (P i) := fun i => by
    obtain ⟨_, h2⟩ := w498802 v y hy0 (P i)
    rwa [hP i] at h2
  refine ⟨fun i => (w350410 _).2 (hs0 i), ?_⟩
  rw [← w592256]
  congr 1
  apply w818548
  · rintro _ ⟨i, rfl⟩
    show v040221 v (s i) ∈ _
    rw [hsr i]
    exact IntermediateField.algebra_adjoin_le_adjoin k _
      (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    exact (w944554 v s hs0 (y i) (hy0 i) (hy i)).isAlgebraic

theorem w100681 {K σ : Type} [Field K] [Algebra k K] [Fintype σ] (y : σ → K)
    (D : Derivation k K K) (P : MvPolynomial σ k) :
    D (aeval y P) = ∑ i, aeval y (pderiv i P) * D (y i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [aeval_C, Derivation.map_algebraMap]
  | add p q hp hq => simp [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp]
    simp only [Derivation.leibniz, map_add, map_mul, pderiv_X, aeval_X, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    congr 1
    · simp [Pi.single_apply]
    · exact Finset.sum_congr rfl fun x _ => by ring

theorem w191231 {K : Type} [Field K] [Algebra k K] (S : w593071 k) {δ J : S.R} (h : w510074 S δ J)
    (y : S.ι → K) (hy : S.v893965 y) (D : Fin S.n → Derivation k K K) :
    aeval y δ ^ S.n * v511422 D (fun b => S.v987712 y (.inl b)) = v511422 D (fun a => y (.inl a)) * aeval y J := by
  classical
  obtain ⟨-, -, N, r, g, c, w368594, hg, hmem⟩ := h
  have hz : ∀ P ∈ S.I, aeval y P = 0 := fun P hP => by
    have h1 : P ∈ w001567 k y := by rw [hy]; exact hP
    exact (RingHom.mem_ker).1 h1
  have key : ∀ a b, aeval y δ * D a (S.v987712 y (.inl b)) =
      ∑ c', D a (y (.inl c')) * aeval y (N c' b) := by
    intro a b
    have hb : ∀ i, aeval y δ * aeval y (pderiv i (S.F (.inl b))) =
        aeval y (Sum.elim (fun a => N a b) (fun _ => 0) i) + ∑ s, aeval y (c b s) * aeval y (pderiv i (g s)) := by
      intro i
      have e := hz _ (hmem b i)
      simp only [map_sub, map_mul, map_sum] at e
      rw [sub_sub, sub_eq_zero] at e
      rw [e]
    have hgs : ∀ s, ∑ i, aeval y (pderiv i (g s)) * D a (y i) = 0 := by
      intro s
      rw [← w100681, hz _ (hg s), map_zero]
    rw [w593071.v987712, w100681, Finset.mul_sum]
    simp_rw [← mul_assoc, hb, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun i s => aeval y (c b s) * aeval y (pderiv i (g s)) * D a (y i))]
    have h0 : ∑ s, ∑ i, aeval y (c b s) * aeval y (pderiv i (g s)) * D a (y i) = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, hgs s, mul_zero]
    rw [h0, add_zero, Fintype.sum_sum_type]
    simp [mul_comm]
  have w841431 : aeval y δ • (Matrix.of fun a b => D a (S.v987712 y (.inl b))) =
      (Matrix.of fun a b => D a (y (.inl b))) * (N.map (aeval y)) := by
    ext a b
    simp [Matrix.mul_apply, key]
  have w557112 := congrArg Matrix.det w841431
  rw [Matrix.det_smul, Matrix.det_mul, Fintype.card_fin] at w557112
  unfold v511422
  rw [w557112, w368594, AlgHom.map_det]
  rfl

theorem w867110 {σ : Type} (F : IntermediateField k Ω) (x : σ → F) (P : MvPolynomial σ k) :
    ((aeval x P : F) : Ω) = aeval (fun i => (x i : Ω)) P := by
  simp

theorem w775820 (F : IntermediateField k Ω) (O : ValuationSubring Ω) :
    (O.comap F.val.toRingHom).valuation.IsEquiv (O.valuation.comap F.val.toRingHom) := by
  rw [Valuation.isEquiv_iff_valuationSubring, ValuationSubring.valuationSubring_valuation]
  ext x
  rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply, ValuationSubring.valuation_le_one_iff,
    ValuationSubring.mem_comap]

theorem w794546 (F : IntermediateField k Ω) (O : ValuationSubring Ω) {m : ℕ} (u : Fin m → F) {β : Ω}
    (h : w892023 O (adjoin k (Set.range fun a => (u a : Ω))) β) :
    ∃ b : F, (b : Ω) = β ∧ w892023 (O.comap F.val.toRingHom) (adjoin k (Set.range u)) b := by
  have hl : adjoin k (Set.range fun a => (u a : Ω)) = lift (adjoin k (Set.range u)) := by
    rw [lift_adjoin, ← Set.range_comp]; rfl
  have e := w775820 F O
  obtain ⟨hm, h0, h1, hg⟩ := h
  rw [hl] at hm hg
  have w312551 : β ∈ F := lift_le _ hm
  set b : F := ⟨β, w312551⟩ with hb
  have w639603 : b ∈ adjoin k (Set.range u) := (mem_lift b).1 hm
  refine ⟨b, rfl, w639603, fun h => h0 (by simpa [hb] using congrArg Subtype.val h), ?_, ?_⟩
  · have := (e.lt_iff_lt (x := b) (y := 1)).2 (by
      rw [Valuation.comap_apply, Valuation.comap_apply, map_one, map_one]; exact h1)
    rwa [map_one] at this
  · intro a ha ha0
    have w073567 : (a : Ω) ∈ lift (adjoin k (Set.range u)) := (mem_lift a).2 ha
    have w485610 : (a : Ω) ≠ 0 := fun h => ha0 (Subtype.ext h)
    obtain ⟨n, hn⟩ := hg _ w073567 w485610
    refine ⟨n, ?_⟩
    rw [← map_zpow₀]
    refine (e.eq_iff (r := a) (s := b ^ n)).2 ?_
    rw [Valuation.comap_apply, Valuation.comap_apply]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_val, map_zpow₀]
    rw [hn]


theorem w648112 (hy : S.v893965 y') (hc : w082618 O y' D) {β β' : Ω}
    (hβ : w892023 O (adjoin k (Set.range fun a => y' (.inl a))) β)
    (hβ' : w892023 O (adjoin k (Set.range fun a => S.v987712 y' (.inl a))) β') :
    ∃ (z : S.ι → ↥(S.w397363 y')) (w619450 : ValuationSubring ↥(S.w397363 y')) (b b' : ↥(S.w397363 y')), S.v893965 z ∧ w082618 w619450 z D ∧
      S.w397363 z = ⊤ ∧ w892023 w619450 (adjoin k (Set.range fun a => z (.inl a))) b ∧
      w892023 w619450 (adjoin k (Set.range fun a => S.v987712 z (.inl a))) b' ∧
      (w619450.valuation (aeval z J / aeval z δ ^ S.n) * w619450.valuation b = w619450.valuation b' →
        O.valuation (aeval y' J / aeval y' δ ^ S.n) * O.valuation β = O.valuation β') := by
  set F := S.w397363 y' with hF
  let z : S.ι → F := fun i => ⟨y' i, subset_adjoin k _ ⟨i, rfl⟩⟩
  have w138866 : ∀ P : MvPolynomial S.ι k, ((aeval z P : F) : Ω) = aeval y' P := fun P => by
    rw [w867110]
  have e := w775820 F O
  obtain ⟨b, hb, hbG⟩ := w794546 F O (fun a => z (.inl a)) (β := β) hβ
  obtain ⟨b', hb', w842700⟩ := w794546 F O (fun a => S.v987712 z (.inl a)) (β := β') (by
    have : (fun a => ((S.v987712 z (.inl a) : F) : Ω)) = fun a => S.v987712 y' (.inl a) := by
      funext a; exact w138866 _
    rw [this]; exact hβ')
  refine ⟨z, O.comap F.val.toRingHom, b, b', ?_, ?_, ?_, hbG, w842700, ?_⟩
  · unfold w593071.v893965 at hy ⊢
    rw [← hy]
    ext P
    simp only [w001567, RingHom.mem_ker]
    exact ⟨fun h => by rw [← w138866, h]; rfl, fun h => Subtype.ext (by rw [w138866, h]; rfl)⟩
  · obtain ⟨hO, w598112, hD⟩ := hc
    refine ⟨fun c => ?_, fun i => ?_, fun P => ?_⟩
    · rw [ValuationSubring.mem_comap]; simpa using hO c
    · rw [ValuationSubring.mem_comap]; exact w598112 i
    · rw [hD P]
      have := e.lt_iff_lt (x := aeval z P) (y := 1)
      simp only [Valuation.comap_apply, map_one] at this
      rw [this, ← w138866 P]
      rfl
  · apply lift_injective
    rw [w593071.w397363, lift_adjoin, lift_top, ← Set.range_comp]; rfl
  · intro H
    have H2 : (O.comap F.val.toRingHom).valuation ((aeval z J / aeval z δ ^ S.n) * b) =
        (O.comap F.val.toRingHom).valuation b' := by rw [map_mul, H]
    have w478572 := (e.eq_iff).1 H2
    simp only [Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_val, map_mul, map_div₀,
      map_pow] at w478572
    rw [← map_mul, ← hb, ← hb', ← w138866, ← w138866]
    convert w478572 using 2
    simp

theorem w755843 (h : w510074 S δ J) (hS : S.w733139) (hy : S.v893965 y) (hD : S.v445937 D) (hc : w082618 O y D)
    (htop : S.w397363 y = ⊤) {β β' : Ω}
    (hβ : w892023 O (adjoin k (Set.range fun a => y (.inl a))) β) (hβ' : w892023 O (adjoin k (Set.range fun a => S.v987712 y (.inl a))) β') :
    O.valuation (aeval y J / aeval y δ ^ S.n) * O.valuation β = O.valuation β' := by
  have w408410 : S.w662836 y := by unfold w593071.w662836; rw [hy]
  have hy' : S.v893965 (S.v987712 y) := (S.w906702 w408410).2 hy
  obtain ⟨hind, hint, hpos⟩ := w424592 S y hy
  obtain ⟨w105903, hint', w842435⟩ := w424592 S (S.v987712 y) hy'
  set E := adjoin k (Set.range fun a => y (.inl a)) with hE
  set E' := adjoin k (Set.range fun a => S.v987712 y (.inl a)) with w745764
  have w894626 : E' ≤ S.w397363 (S.v987712 y) := adjoin_le_iff.2 (by rintro _ ⟨a, rfl⟩; exact subset_adjoin k _ ⟨.inl a, rfl⟩)
  have happ : S.w397363 (S.v987712 y) ≤ S.w397363 y := by rw [htop]; exact le_top
  have hmul := relfinrank_mul_relfinrank w894626 happ
  rw [S.w781681 hy] at hmul
  have hfE : Module.finrank E Ω = E.relfinrank (S.w397363 y) := by rw [htop, relfinrank_top_right]
  have w825749 : Module.finrank E' Ω = E'.relfinrank (S.w397363 y) := by rw [htop, relfinrank_top_right]
  have w772245 : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank E Ω < p := by
    intro p hp hp0
    have := hS p hp hp0 Ω y hy
    rw [hfE]
    have h1 : 1 ≤ S.d ^ S.n := Nat.one_le_pow _ _ (by have := S.two_le; omega)
    calc E.relfinrank (S.w397363 y) ≤ E.relfinrank (S.w397363 y) * S.d ^ S.n := Nat.le_mul_of_pos_right _ h1
      _ < p := this
  have w028070 : ∀ p : ℕ, p.Prime → (p : k) = 0 → Module.finrank E' Ω < p := by
    intro p hp hp0
    have := hS p hp hp0 Ω (S.v987712 y) hy'
    rw [w825749, ← hmul]
    exact this
  haveI : FiniteDimensional E Ω := Module.finite_of_finrank_pos (by rw [hfE]; exact hpos)
  haveI : FiniteDimensional E' Ω := Module.finite_of_finrank_pos (by rw [w825749, ← hmul]; exact Nat.mul_pos w842435 (by
    have := S.two_le; positivity))

  have w592256 : Algebra.trdeg k Ω = S.n := by
    have h1 := (S.w023851 w408410).1 hy
    unfold v159054 at h1
    rw [← (topEquiv (F := k) (E := Ω)).trdeg_eq, ← h1]
    show Algebra.trdeg k (⊤ : IntermediateField k Ω) = Algebra.trdeg k (S.w397363 y)
    rw [htop]
  haveI : FiniteDimensional (adjoin k (Set.range y)) Ω := by
    have h1 : adjoin k (Set.range y) = ⊤ := htop
    rw [h1]
    exact Module.finite_of_finrank_pos (by rw [IntermediateField.finrank_top]; norm_num)
  obtain ⟨v, w772319, hvy⟩ := w923763 y O D hc (by rw [w592256, ← hD.2.2])
  have hequiv : v.val.IsEquiv O.valuation := by
    have := Valuation.isEquiv_valuation_valuationSubring v.val
    rw [show v.val.valuationSubring = O from w772319] at this
    exact this

  have hvt : w764325 (fun a => y (.inl a)) v :=
    w579126 y _ v hvy (fun a => Algebra.subset_adjoin ⟨.inl a, rfl⟩) hint
  have w059755 : w764325 (fun a => S.v987712 y (.inl a)) v := by
    refine w579126 y _ v hvy (fun a => ?_) (fun i => ?_)
    · rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩
    · rw [w955610.D.w466619]
      intro O' w494166
      have h1 : ∀ j, S.v987712 y j ∈ O' := fun j => (w955610.D.w466619 _ _).1 (hint' j) O' w494166
      have h2 : ∀ a ∈ Algebra.adjoin k (Set.range (S.v987712 y)), a ∈ O' := by
        intro a ha
        rw [Algebra.adjoin_range_eq_range_aeval] at ha
        obtain ⟨P, rfl⟩ := ha
        have hC : ∀ c : k, algebraMap k Ω c ∈ O' := fun c =>
          w494166 _ (Subalgebra.algebraMap_mem _ c)
        induction P using MvPolynomial.induction_on with
        | C a => simpa using hC a
        | add p q hp hq => simpa using O'.add_mem _ _ hp hq
        | mul_X p i hp => simpa using O'.mul_mem _ _ hp (h1 i)
      exact (w955610.D.w466619 _ _).1 (S.w757424 w408410 i) O' h2
  have hgen : ∀ {F : IntermediateField k Ω} {b : Ω}, w892023 O F b → v.val b < 1 ∧
      ∀ a ∈ F, a ≠ 0 → ∃ m : ℤ, v.val a = v.val b ^ m := by
    intro F b hb
    refine ⟨?_, fun a ha ha0 => ?_⟩
    · have := (hequiv.lt_iff_lt (x := b) (y := 1)).2 (by simpa using hb.2.2.1)
      simpa using this
    · obtain ⟨m, hm⟩ := hb.2.2.2 a ha ha0
      refine ⟨m, ?_⟩
      rw [← map_zpow₀]
      exact hequiv.eq_iff.2 (by rw [map_zpow₀]; exact hm)
  obtain ⟨A1, w109557, hK0, hj0, w116903⟩ := w346907 (fun a => y (.inl a)) hind w772245 v hvt β hβ.1 hβ.2.1
    (hgen hβ).1 (hgen hβ).2
  obtain ⟨w971503, D1, hK1, hj1, w122121⟩ := w346907 (fun a => S.v987712 y (.inl a)) w105903 w028070 v w059755 β' hβ'.1
    hβ'.2.1 (hgen hβ').1 (hgen hβ').2
  have hδ : aeval y δ ≠ 0 := by
    intro h0
    apply h.1
    rw [← hy]
    exact h0
  set r := aeval y J / aeval y δ ^ S.n with hr
  have hch : ∀ D : Fin S.n → Derivation k Ω Ω, v511422 D (fun b => S.v987712 y (.inl b)) = v511422 D (fun a => y (.inl a)) * r := by
    intro D
    have := w191231 S h y hy D
    rw [hr, mul_div_assoc', eq_div_iff (pow_ne_zero _ hδ), mul_comm _ (aeval y δ ^ S.n), this]
  have w574162 := hch D1
  have w853608 := hch w109557
  have hr0 : r ≠ 0 := by
    intro h0; rw [h0, mul_zero] at w574162; exact hj1 w574162
  have w417179 : v511422 D1 (fun a => y (.inl a)) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at w574162; exact hj1 w574162
  have w538025 : v511422 w109557 (fun b => S.v987712 y (.inl b)) ≠ 0 := by
    rw [w853608]; exact mul_ne_zero hj0 hr0
  have e1 := (v.v364476 w417179).1 (A1 D1 hK1)
  have e2 := (v.v364476 w538025).1 (w971503 w109557 hK0)
  rw [w574162, v.v232594 w417179 hr0] at w122121
  rw [w853608, v.v232594 hj0 hr0, w116903] at e2
  have w472461 : v.v121985 (r * β) = v.v121985 β' := by
    rw [v.v232594 hr0 hβ.2.1]; omega
  have w107972 : v.val (r * β) = v.val β' := by
    rw [v.v994837 (mul_ne_zero hr0 hβ.2.1), v.v994837 hβ'.2.1, w472461]
  rw [← map_mul]
  exact hequiv.eq_iff.1 w107972

theorem w510074.val (h : w510074 S δ J) (hS : S.w733139) (hy : S.v893965 y) (hD : S.v445937 D) (hc : w082618 O y D) {β β' : Ω}
    (hβ : w892023 O (adjoin k (Set.range fun a => y (.inl a))) β) (hβ' : w892023 O (adjoin k (Set.range fun a => S.v987712 y (.inl a))) β') :
    O.valuation (aeval y J / aeval y δ ^ S.n) * O.valuation β = O.valuation β' := by
  obtain ⟨z, w619450, b, b', h1, h2, h3, h4, h5, w911673⟩ := w648112 hy hc hβ hβ'
  exact w911673 (w755843 h hS h1 hD h2 h3 h4 h5)
def w917840 (S : w593071 k) (δ J : S.R) (l : ℕ) (y : S.ι → Ω) : Ω :=
  ∏ i ∈ Finset.range l, aeval (S.v987712^[i] y) J / aeval (S.v987712^[i] y) δ ^ S.n
theorem w069759 (p : ℕ → Prop) [DecidablePred p] (n c L l : ℕ)
    (hl : 2 * c + 2 * n * L < l) (hV : l ≤ n * ((Finset.range l).filter p).card + c) :
    ∃ m, m + L ≤ l ∧ ∀ u ≤ L, u ≤ 2 * n * ((Finset.range u).filter fun i => p (m + i)).card := by
  classical
  set g : ℕ → ℕ := fun i => if p i then 1 else 0 with hg
  have hcard : ∀ a u, ((Finset.range u).filter fun i => p (a + i)).card = ∑ i ∈ Finset.range u, g (a + i) := by
    intro a u; rw [Finset.card_filter]
  have hcard0 : ∀ u, ((Finset.range u).filter p).card = ∑ i ∈ Finset.range u, g i := by
    intro u; rw [Finset.card_filter]
  have w366172 : ∀ i, g i ≤ 1 := by intro i; simp only [hg]; split_ifs <;> omega
  have w325597 : ∀ a u, ∑ i ∈ Finset.range u, g (a + i) ≤ u := by
    intro a u
    calc ∑ i ∈ Finset.range u, g (a + i) ≤ ∑ _i ∈ Finset.range u, 1 := Finset.sum_le_sum fun i _ => w366172 _
      _ = u := by simp
  set V : ℕ → ℕ := fun i => ∑ t ∈ Finset.range i, g t with w885043
  have w247023 : ∀ a u, V (a + u) = V a + ∑ i ∈ Finset.range u, g (a + i) := fun a u => Finset.sum_range_add _ _ _
  set f : ℕ → ℤ := fun i => 2 * n * (V i : ℤ) - i with w388461
  obtain ⟨m, hm, w159613⟩ := Finset.exists_min_image (Finset.range (l + 1)) f ⟨0, by simp⟩
  have hm' : m ≤ l := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hm
  have w029106 : f 0 = 0 := by simp [w388461, w885043]
  have hfm : f m ≤ 0 := w029106 ▸ w159613 0 (by simp)
  have w240451 : 2 * (n : ℤ) * (V m : ℤ) - m ≤ 0 := by simpa [w388461] using hfm
  have hVl : l ≤ n * V l + c := by rw [hcard0] at hV; exact hV
  refine ⟨m, ?_, ?_⟩
  · by_contra hcon
    obtain ⟨r, hr⟩ : ∃ r, l = m + r := ⟨l - m, by omega⟩
    have w975158 : r < L := by omega
    have h1 := w247023 m r
    have h2 := w325597 m r
    rw [← hr] at h1
    set s := ∑ i ∈ Finset.range r, g (m + i)
    have h3 : n * s ≤ n * L := Nat.mul_le_mul_left n (by omega)
    have w736046 : (l : ℤ) ≤ n * ((V m : ℤ) + s) + c := by
      have := hVl; rw [h1] at this; exact_mod_cast this
    have w977972 : (n : ℤ) * s ≤ n * L := by exact_mod_cast h3
    have hl' : 2 * (c : ℤ) + 2 * n * L < l := by exact_mod_cast hl
    have hr' : (l : ℤ) = m + r := by exact_mod_cast hr
    nlinarith
  · intro u hu
    have w952903 : m + u ∈ Finset.range (l + 1) := by
      by_contra hcon
      have : l < m + u := by simpa [Finset.mem_range] using hcon
      exact absurd this (by
        have key : m + L ≤ l := by
          by_contra w009678
          obtain ⟨r, hr⟩ : ∃ r, l = m + r := ⟨l - m, by omega⟩
          have w975158 : r < L := by omega
          have h1 := w247023 m r
          have h2 := w325597 m r
          rw [← hr] at h1
          set s := ∑ i ∈ Finset.range r, g (m + i)
          have h3 : n * s ≤ n * L := Nat.mul_le_mul_left n (by omega)
          have w736046 : (l : ℤ) ≤ n * ((V m : ℤ) + s) + c := by
            have := hVl; rw [h1] at this; exact_mod_cast this
          have w977972 : (n : ℤ) * s ≤ n * L := by exact_mod_cast h3
          have hl' : 2 * (c : ℤ) + 2 * n * L < l := by exact_mod_cast hl
          have hr' : (l : ℤ) = m + r := by exact_mod_cast hr
          nlinarith
        omega)
    have hle := w159613 _ w952903
    have h1 := w247023 m u
    rw [hcard]
    set s := ∑ i ∈ Finset.range u, g (m + i)
    have : f m ≤ 2 * n * ((V m : ℤ) + s) - (m + u : ℕ) := by
      have := hle; simp only [w388461] at this ⊢; rw [h1] at this; push_cast at this ⊢; linarith
    simp only [w388461] at this
    have : (u : ℤ) ≤ 2 * n * s := by push_cast at this; linarith
    exact_mod_cast this


open Classical in
theorem w755207 (S : w593071 k) (Δ : S.R) (z : S.ι → k) (C : ℕ)
    (w619423 : ∀ l, ∃ y, S.w662836 y ∧ S.v987712^[l] y = z ∧ S.d ^ l ≤
      C * S.d ^ (S.n * ((Finset.range l).filter fun i => MvPolynomial.eval (S.v987712^[i] y) Δ = 0).card)) (L : ℕ) :
    ∃ (w : ℕ → S.ι → k) (j : ℕ), S.v987712^[j] (w 0) = z ∧ ∀ u ≤ L, S.v987712 (w (u + 1)) = w u ∧
      u ≤ 2 * S.n * {i | i < u ∧ MvPolynomial.eval (w i) Δ = 0}.ncard := by
  obtain ⟨y, hy, hyz, w590547⟩ := w619423 (2 * C + 2 * S.n * (L + 2) + 1)
  set l := 2 * C + 2 * S.n * (L + 2) + 1 with hl
  set V := ((Finset.range l).filter fun i => MvPolynomial.eval (S.v987712^[i] y) Δ = 0).card with w885043
  have w965019 : l ≤ S.n * V + C := by
    by_contra hcon
    have h2 : 1 < S.d := by have := S.two_le; omega
    have h3 : C + 1 < S.d ^ (C + 1) := Nat.lt_pow_self h2
    have h4 : S.d ^ (S.n * V) * S.d ^ (C + 1) ≤ S.d ^ l := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have hX : 0 < S.d ^ (S.n * V) := by positivity
    nlinarith
  have hrefl : ((Finset.range l).filter fun i => MvPolynomial.eval (S.v987712^[l - 1 - i] y) Δ = 0).card = V := by
    rw [w885043, Finset.card_filter, Finset.card_filter]
    exact Finset.sum_range_reflect (fun j => if MvPolynomial.eval (S.v987712^[j] y) Δ = 0 then 1 else 0) l
  obtain ⟨m, hm, w469651⟩ := w069759 (fun i => MvPolynomial.eval (S.v987712^[l - 1 - i] y) Δ = 0) S.n C (L + 2) l
    (by omega) (by rw [hrefl]; exact w965019)
  refine ⟨fun i => S.v987712^[l - 1 - (m + i)] y, m + 1, ?_, ?_⟩
  · show S.v987712^[m + 1] (S.v987712^[l - 1 - (m + 0)] y) = z
    rw [← Function.iterate_add_apply, ← hyz]
    congr 1
    omega
  · intro u hu
    refine ⟨?_, ?_⟩
    · show S.v987712 (S.v987712^[l - 1 - (m + (u + 1))] y) = S.v987712^[l - 1 - (m + u)] y
      rw [← Function.iterate_succ_apply' S.v987712]
      congr 1
      omega
    · have hc := w469651 u (by omega)
      have hs : {i | i < u ∧ MvPolynomial.eval (S.v987712^[l - 1 - (m + i)] y) Δ = 0} =
          ↑((Finset.range u).filter fun i => MvPolynomial.eval (S.v987712^[l - 1 - (m + i)] y) Δ = 0) := by
        ext i; simp
      rw [hs, Set.ncard_coe_finset]
      exact hc

open Classical in
theorem w162089 (S : w593071 k) (hS : S.w733139) (Δ : S.R) (hΔ : ∀ D : Ideal S.R, Δ ∉ D → S.Loc 1 D 1) :
    ∀ (l : ℕ) (y : S.ι → k), S.w662836 y → ∃ e, S.Loc l (w001567 k y) e ∧
      e ≤ S.d ^ (S.n * ((Finset.range l).filter fun i => MvPolynomial.eval (S.v987712^[i] y) Δ = 0).card) := by
  have hprime : ∀ y : S.ι → k, (w001567 k y).IsPrime := fun y => by unfold w001567; exact RingHom.ker_isPrime _
  intro l
  induction l with
  | zero =>
    intro y hy
    obtain ⟨e, -, he, hl, -⟩ := S.w724722 hS 0 (hprime y) hy
    exact ⟨e, hl, by simpa using he⟩
  | succ l ih =>
    intro y hy
    obtain ⟨e', w681963, hb'⟩ := ih (S.v987712 y) hy.v987712
    have w489992 : S.push^[1] (w001567 k y) = w001567 k (S.v987712 y) := by rw [Function.iterate_one, S.w623717]
    have he'' : S.Loc l (S.push^[1] (w001567 k y)) e' := by rw [w489992]; exact w681963
    have hc : ((Finset.range (l + 1)).filter fun i => MvPolynomial.eval (S.v987712^[i] y) Δ = 0).card =
        (if MvPolynomial.eval y Δ = 0 then 1 else 0) +
          ((Finset.range l).filter fun i => MvPolynomial.eval (S.v987712^[i] (S.v987712 y)) Δ = 0).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ', add_comm]
      congr 1
    by_cases hz : MvPolynomial.eval y Δ = 0
    · obtain ⟨e1, -, he1, w239942, -⟩ := S.w724722 hS 1 (hprime y) hy
      refine ⟨e1 * e', ?_, ?_⟩
      · have := S.w735781 hS w239942 he''
        rwa [add_comm] at this
      · rw [hc, if_pos hz, mul_add, pow_add, mul_one]
        exact Nat.mul_le_mul (by simpa using he1) hb'
    · have h1 : S.Loc 1 (w001567 k y) 1 := hΔ _ (by
        simp only [w001567, RingHom.mem_ker, MvPolynomial.coe_aeval_eq_eval]; exact hz)
      refine ⟨1 * e', ?_, ?_⟩
      · have := S.w735781 hS h1 he''
        rwa [add_comm] at this
      · rw [hc, if_neg hz]
        simpa using hb'

theorem w228703 (hS : S.w733139) {Δ : S.R} (hΔ : ∀ D : Ideal S.R, Δ ∉ D → S.Loc 1 D 1) {z : S.ι → k} (hz : S.w662836 z)
    (h : ¬ S.w641392 z) (L : ℕ) : ∃ (w : ℕ → S.ι → k) (j : ℕ), S.v987712^[j] (w 0) = z ∧ ∀ u ≤ L, S.v987712 (w (u + 1)) = w u ∧
      u ≤ 2 * S.n * {i | i < u ∧ eval (w i) Δ = 0}.ncard := by
  obtain ⟨P, hP, hPz⟩ : ∃ P ∉ S.I, ∀ (j : ℕ) (z' : S.ι → k), S.w662836 z' → S.v987712^[j] z' = z → eval z' P = 0 := by
    by_contra hc
    apply h
    intro P hP
    by_contra w009678
    apply hc
    refine ⟨P, hP, fun j z' h1 h2 => ?_⟩
    by_contra h3
    exact w009678 ⟨j, z', h1, h2, h3⟩
  obtain ⟨C, hC⟩ := S.w184600 hP
  refine w755207 S Δ z C ?_ L
  intro l
  obtain ⟨y, e, hy, hyz, hloc, hbl⟩ := S.w342543 (Ω := k) hS l hz
  obtain ⟨e', w503237, hb'⟩ := w162089 S hS Δ hΔ l y hy
  obtain ⟨e0, -, -, -, huniq⟩ := S.w724722 hS l (D := w001567 k y) (by unfold w001567; exact RingHom.ker_isPrime _) hy
  have hee : e = e' := (huniq e hloc).trans (huniq e' w503237).symm
  have w423081 : {y' | S.w662836 y' ∧ S.v987712^[l] y' = z ∧ aeval y' P = 0} = {y' | S.w662836 y' ∧ S.v987712^[l] y' = z} := by
    ext y'
    simp only [Set.mem_setOf_eq]
    constructor
    · exact fun h => ⟨h.1, h.2.1⟩
    · intro h
      exact ⟨h.1, h.2, by simpa [MvPolynomial.coe_aeval_eq_eval] using hPz l y' h.1 h.2⟩
  have w144644 := hC k l z
  rw [w423081] at w144644
  refine ⟨y, hy, hyz, ?_⟩
  have hpos : 0 < S.d ^ (l * S.n) := by have := S.two_le; positivity
  have hm : S.d ^ (l * S.n) * S.d ^ l ≤ S.d ^ (l * S.n) * (C * e) := by
    calc S.d ^ (l * S.n) * S.d ^ l ≤ e * {y' | S.w662836 y' ∧ S.v987712^[l] y' = z}.ncard * S.d ^ l :=
          Nat.mul_le_mul_right _ hbl
      _ = e * ({y' | S.w662836 y' ∧ S.v987712^[l] y' = z}.ncard * S.d ^ l) := by ring
      _ ≤ e * (C * S.d ^ (l * S.n)) := Nat.mul_le_mul_left _ w144644
      _ = S.d ^ (l * S.n) * (C * e) := by ring
  calc S.d ^ l ≤ C * e := Nat.le_of_mul_le_mul_left hm hpos
    _ ≤ _ := Nat.mul_le_mul_left _ (hee ▸ hb')
end

theorem w624556 {R : Type} [CommRing R] (φ : R →+* R) (p : ℕ → Ideal R)
    (hφ : ∀ u, (p (u + 1)).comap φ = p u) (b : ℕ) : ∀ (n : ℕ) (a : R), a ∈ p n → φ^[b] a ∈ p (n + b) := by
  induction b with
  | zero => intro n a ha; simpa using ha
  | succ b ih =>
    intro n a ha
    have h1 : φ a ∈ p (n + 1) := by
      have : a ∈ (p (n + 1)).comap φ := by rw [hφ n]; exact ha
      exact this
    have h2 := ih (n + 1) (φ a) h1
    rw [Function.iterate_succ_apply]
    have e : n + 1 + b = n + (b + 1) := by omega
    rw [e] at h2
    exact h2

theorem w952200 {R : Type} [CommRing R] [IsNoetherianRing R] (φ : R →+* R) (p : ℕ → Ideal R) (hp : ∀ u, (p u).IsPrime)
    (hφ : ∀ u, (p (u + 1)).comap φ = p u) {g : R} (h : ¬ w418408 {u | g ∈ p u}) : ∃ (Y : Ideal R) (b u : ℕ), 0 < b ∧ g ∈ Y ∧
      (∀ a ∈ Y, φ^[b] a ∈ Y) ∧ Y ≤ p u := by
  obtain ⟨Y, w818642, hL, hmax⟩ := w376587 p hp {u | g ∈ p u} h
  have w101366 : g ∈ Y := by
    by_contra hg
    apply hL
    refine w418408.mono (hmax g hg) ?_
    intro u hu
    exact ⟨hu.1, hu.2, hu.1⟩
  obtain ⟨b, hb, hT⟩ := w838750 hL
  have w713276 : ({u | u ∈ {u | g ∈ p u} ∧ Y ≤ p u} : Set ℕ).Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty] at he
    apply hL
    rw [he]
    exact w418408.v910795 Set.finite_empty
  obtain ⟨u, w974308, hu2⟩ := w713276
  refine ⟨Y, b, u, hb, w101366, ?_, hu2⟩
  intro a ha
  by_contra hab
  apply hT
  have hA := (w667994 {u | u ∈ {u | g ∈ p u} ∧ Y ≤ p u ∧ φ^[b] a ∈ p u} b).2 (hmax _ hab)
  refine w418408.mono hA ?_
  intro n hn
  obtain ⟨hn1, hn2⟩ := hn
  exact ⟨hn2.1, hn2.2, w624556 φ p hφ b n a (hn1.2 ha)⟩
def w360382 {Ω ι : Type} [Field Ω] [Algebra w687479 Ω] (V : ValuationSubring w687479) (W : ValuationSubring Ω) (t : ι → Ω) : Prop :=
  ∀ P : MvPolynomial ι w687479, w600930 V P → aeval t P ∈ W ∧ (W.valuation (aeval t P) < 1 ↔ w296764 V P = 0)
theorem w178003 {Ω ι : Type} [Field Ω] [Algebra w687479 Ω] [Fintype ι] (V : ValuationSubring w687479)
    (t : ι → Ω) (P : MvPolynomial ι w687479) (hP : w600930 V P) :
    aeval t P ∈ Subring.closure (algebraMap w687479 Ω '' V ∪ Set.range t) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Subring.sum_mem _ fun d _ => Subring.mul_mem _ ?_ (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
  · exact Subring.subset_closure (Or.inl ⟨_, hP d, rfl⟩)
  · exact Subring.subset_closure (Or.inr ⟨i, rfl⟩)

theorem w864976 (V : ValuationSubring w687479) : w657514 V 0 = 0 := by
  rw [w657514, dite_cond_eq_true (eq_true V.zero_mem)]
  exact map_zero (IsLocalRing.residue V)

theorem w167349 {ι : Type} (V : ValuationSubring w687479) (P : MvPolynomial ι w687479)
    (m : ι →₀ ℕ) : (w296764 V P).coeff m = w657514 V (P.coeff m) := by
  classical
  unfold w296764
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h]
    exact (w864976 V).symm

theorem w174617 {c : w687479} (V : ValuationSubring w687479) (hc : c ∈ V) :
    w657514 V c = 0 ↔ V.valuation c < 1 := by
  simp only [w657514, hc, dite_true]
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]

theorem w481295 {K : Type} [Field K] (O : ValuationSubring K) {y : K} (hy : y ≠ 0) :
    O.valuation y < 1 ↔ y⁻¹ ∉ O := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
  simp [hy]

theorem w858563 {Ω : Type} [Field Ω] [Algebra w687479 Ω] (V : ValuationSubring w687479)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap w687479 Ω) = V) (c : w687479) :
    O.valuation (algebraMap w687479 Ω c) < 1 ↔ V.valuation c < 1 := by
  by_cases h0 : c = 0
  · subst h0; simp
  have h1 : algebraMap w687479 Ω c ≠ 0 := (map_ne_zero _).2 h0
  rw [w481295 O h1, w481295 V h0, ← map_inv₀, ← hO,
    ValuationSubring.mem_comap]

theorem w457916 {Ω : Type} [Field Ω] [Algebra w687479 Ω] (V : ValuationSubring w687479)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap w687479 Ω) = V) (c : w687479) :
    O.valuation (algebraMap w687479 Ω c) ≤ 1 ↔ c ∈ V := by
  rw [ValuationSubring.valuation_le_one_iff, ← hO, ValuationSubring.mem_comap]

theorem w679374 {Ω ι : Type} [Field Ω] [Algebra w687479 Ω] (V : ValuationSubring w687479)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap w687479 Ω) = V) (t : ι → Ω)
    (w107972 : ∀ P : MvPolynomial ι w687479,
      O.valuation (aeval t P) = P.support.sup fun α => O.valuation (algebraMap w687479 Ω (P.coeff α)))
    (P : MvPolynomial ι w687479) : O.valuation (aeval t P) ≤ 1 ↔ w600930 V P := by
  rw [w107972, Finset.sup_le_iff]
  constructor
  · intro h m
    by_cases hm : m ∈ P.support
    · exact (w457916 V O hO _).1 (h m hm)
    · rw [MvPolynomial.notMem_support_iff.mp hm]; exact V.zero_mem
  · intro h m _
    exact (w457916 V O hO _).2 (h m)

theorem w470944 {Ω ι : Type} [Field Ω] [Algebra w687479 Ω] (V : ValuationSubring w687479)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap w687479 Ω) = V) (t : ι → Ω)
    (w107972 : ∀ P : MvPolynomial ι w687479,
      O.valuation (aeval t P) = P.support.sup fun α => O.valuation (algebraMap w687479 Ω (P.coeff α)))
    (P : MvPolynomial ι w687479) (hP : w600930 V P) : O.valuation (aeval t P) < 1 ↔ w296764 V P = 0 := by
  rw [w107972, Finset.sup_lt_iff (by rw [bot_eq_zero'']; exact zero_lt_iff.2 one_ne_zero)]
  rw [MvPolynomial.ext_iff]
  simp only [w167349, AddMonoidAlgebra.coeff_zero]
  constructor
  · intro h m
    by_cases hm : m ∈ P.support
    · exact (w174617 V (hP m)).2 ((w858563 V O hO _).1 (h m hm))
    · rw [MvPolynomial.notMem_support_iff.mp hm]; exact w864976 V
  · intro h m _
    exact (w858563 V O hO _).2 ((w174617 V (hP m)).1 (h m))

theorem w684984 {K : Type} [Field K] (p : Polynomial K) (n : ℕ) :
    (p.toMvPolynomial ()).coeff (Finsupp.single () n) = p.coeff n := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add, hp, hq, Polynomial.coeff_add]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.toMvPolynomial_C,
      Polynomial.toMvPolynomial_X, MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
    simp only [(Finsupp.single_injective ()).eq_iff]

theorem w145313 {K : Type} [Field K] (O : ValuationSubring K) (F Q G : Polynomial K)
    (hF : F.Monic) (hG : G = F * Q) (w568790 : ∀ n, G.coeff n ∈ O) (w308160 : G.leadingCoeff ≠ 0)
    (hl : G.leadingCoeff⁻¹ ∈ O) (n : ℕ) : F.coeff n ∈ O := by
  classical
  let L := FractionRing (MvPolynomial Unit K)
  let x : Unit → L := fun s => algebraMap (MvPolynomial Unit K) L (MvPolynomial.X s)
  have hx : AlgebraicIndependent K x :=
    (MvPolynomial.algebraicIndependent_X _ _ :
      AlgebraicIndependent K (MvPolynomial.X : Unit → MvPolynomial Unit K)).map'
      (f := IsScalarTower.toAlgHom K (MvPolynomial Unit K) L) (IsFractionRing.injective _ _)
  obtain ⟨O', hcomap, w494166⟩ := w776436 O x hx
  have hmem : ∀ c : K, algebraMap K L c ∈ O' ↔ c ∈ O := fun c => by
    rw [← ValuationSubring.mem_comap, hcomap]
  let ν : Polynomial K → O'.ValueGroup := fun p => O'.valuation (Polynomial.aeval (x ()) p)
  have hν : ∀ p : Polynomial K, ν p = (p.toMvPolynomial ()).support.sup
      fun α => O'.valuation (algebraMap K L ((p.toMvPolynomial ()).coeff α)) := fun p => by
    show O'.valuation (Polynomial.aeval (x ()) p) = _
    rw [← MvPolynomial.aeval_toMvPolynomial x () p, w494166]
  have w639332 : ∀ (p : Polynomial K) (k : ℕ), O'.valuation (algebraMap K L (p.coeff k)) ≤ ν p := fun p k => by
    rw [hν]
    by_cases hk : p.coeff k = 0
    · rw [hk, map_zero, map_zero]; exact zero_le'
    · have hα : Finsupp.single () k ∈ (p.toMvPolynomial ()).support := by
        rw [MvPolynomial.mem_support_iff, w684984]; exact hk
      have := Finset.le_sup (f := fun α => O'.valuation (algebraMap K L ((p.toMvPolynomial ()).coeff α))) hα
      rwa [w684984] at this
  have w417284 : ν G ≤ 1 := by
    rw [hν]
    refine Finset.sup_le fun α _ => ?_
    rw [ValuationSubring.valuation_le_one_iff, hmem,
      show α = Finsupp.single () (α ()) from Finsupp.unique_single α, w684984]
    exact w568790 _
  have hlc : G.leadingCoeff = Q.leadingCoeff := by
    rw [hG, Polynomial.leadingCoeff_mul, hF.leadingCoeff, one_mul]
  have w146387 : 1 ≤ ν Q := by
    refine le_trans ?_ (w639332 Q Q.natDegree)
    have e1 : Q.coeff Q.natDegree = G.leadingCoeff := hlc.symm
    rw [e1]
    have h2 : (algebraMap K L G.leadingCoeff)⁻¹ ∈ O' := by rw [← map_inv₀, hmem]; exact hl
    have h3 := O'.valuation.map_mul (algebraMap K L G.leadingCoeff) (algebraMap K L G.leadingCoeff)⁻¹
    rw [mul_inv_cancel₀ ((map_ne_zero _).2 w308160), map_one] at h3
    calc (1 : O'.ValueGroup) = _ := h3
      _ ≤ _ := mul_le_of_le_one_right' ((ValuationSubring.valuation_le_one_iff _ _).2 h2)
  have w203289 : ν F ≤ 1 := by
    have hm : ν G = ν F * ν Q := by
      show O'.valuation (Polynomial.aeval (x ()) G) =
        O'.valuation (Polynomial.aeval (x ()) F) * O'.valuation (Polynomial.aeval (x ()) Q)
      rw [hG, map_mul, map_mul]
    calc ν F ≤ ν F * ν Q := le_mul_of_one_le_right' w146387
      _ = ν G := hm.symm
      _ ≤ 1 := w417284
  rw [← hmem, ← ValuationSubring.valuation_le_one_iff]
  exact (w639332 F n).trans w203289

theorem w743440 {Ω ι : Type} [Field Ω] [Algebra w687479 Ω] (V : ValuationSubring w687479)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap w687479 Ω) = V) (t : ι → Ω)
    (w107972 : ∀ P : MvPolynomial ι w687479,
      O.valuation (aeval t P) = P.support.sup fun α => O.valuation (algebraMap w687479 Ω (P.coeff α))) :
    ∀ y ∈ Subring.closure (algebraMap w687479 Ω '' V ∪ Set.range t), y ∈ O := by
  classical
  have : Subring.closure (algebraMap w687479 Ω '' V ∪ Set.range t) ≤ O.toSubring := by
    rw [Subring.closure_le]
    rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
    · show _ ∈ O
      rw [← ValuationSubring.valuation_le_one_iff, w457916 V O hO]
      exact hc
    · show _ ∈ O
      rw [← MvPolynomial.aeval_X (R := w687479) t i, ← ValuationSubring.valuation_le_one_iff,
        w679374 V O hO t w107972]
      intro m
      rw [MvPolynomial.coeff_X']
      split_ifs
      exacts [V.one_mem, V.zero_mem]
  exact fun y hy => this hy

theorem w202128 {Ω ι : Type} [Field Ω] [Algebra w687479 Ω] [Fintype ι] (V : ValuationSubring w687479)
    {t : ι → Ω} (ht : AlgebraicIndependent w687479 t) {a : Ω} (ha : IsIntegral (Algebra.adjoin w687479 (Set.range t)) a)
    (O : ValuationSubring Ω) (hO : O.comap (algebraMap w687479 Ω) = V)
    (w107972 : ∀ P : MvPolynomial ι w687479,
      O.valuation (aeval t P) = P.support.sup fun α => O.valuation (algebraMap w687479 Ω (P.coeff α)))
    (G : Polynomial Ω) (w568790 : ∀ n, G.coeff n ∈ Subring.closure (algebraMap w687479 Ω '' V ∪ Set.range t))
    (w292498 : Polynomial.eval a G = 0) (w308160 : G.leadingCoeff ≠ 0) (hl : G.leadingCoeff⁻¹ ∈ O) :
    IsIntegral (Subring.closure (algebraMap w687479 Ω '' V ∪ Set.range t)) a := by
  classical
  set B := Subring.closure (algebraMap w687479 Ω '' V ∪ Set.range t) with hB
  let _ : Algebra (MvPolynomial ι w687479) Ω := (aeval t : MvPolynomial ι w687479 →ₐ[w687479] Ω).toRingHom.toAlgebra
  have ham : ∀ P : MvPolynomial ι w687479, algebraMap (MvPolynomial ι w687479) Ω P = aeval t P := fun _ => rfl
  have hinj : Function.Injective (algebraMap (MvPolynomial ι w687479) Ω) :=
    algebraicIndependent_iff_injective_aeval.1 ht
  have : Module.IsTorsionFree (MvPolynomial ι w687479) Ω :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have w350021 : IsIntegral (MvPolynomial ι w687479) a := by
    obtain ⟨p, w527694, hp⟩ := ha
    refine ⟨p.map (ht.aevalEquiv.symm : Algebra.adjoin w687479 (Set.range t) ≃ₐ[w687479] MvPolynomial ι w687479).toRingEquiv.toRingHom,
      w527694.map _, ?_⟩
    have e : (algebraMap (MvPolynomial ι w687479) Ω).comp
        (ht.aevalEquiv.symm : Algebra.adjoin w687479 (Set.range t) ≃ₐ[w687479] MvPolynomial ι w687479).toRingEquiv.toRingHom =
        algebraMap (Algebra.adjoin w687479 (Set.range t)) Ω := RingHom.ext fun y => ht.aeval_repr y
    rw [Polynomial.eval₂_map, e]
    exact hp
  have w885552 : ∀ y ∈ B, y ∈ Set.range (algebraMap (MvPolynomial ι w687479) Ω) := by
    have : B ≤ (algebraMap (MvPolynomial ι w687479) Ω).range := by
      rw [hB, Subring.closure_le]
      rintro _ (⟨c, -, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨MvPolynomial.C c, by rw [ham, MvPolynomial.aeval_C]⟩
      · exact ⟨MvPolynomial.X i, by rw [ham, MvPolynomial.aeval_X]⟩
    intro y hy
    exact RingHom.mem_range.1 (this hy)
  obtain ⟨w476069, w967377⟩ := (Polynomial.mem_lifts G).1 ((Polynomial.lifts_iff_coeff_lifts G).2 fun n => w885552 _ (w568790 n))
  have w374284 : Polynomial.aeval a w476069 = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, w967377]
    exact w292498
  obtain ⟨Q, hQ⟩ := minpoly.isIntegrallyClosed_dvd w350021 w374284
  have w868228 := w743440 V O hO t w107972
  have hFc : ∀ n, ((minpoly (MvPolynomial ι w687479) a).map (algebraMap (MvPolynomial ι w687479) Ω)).coeff n ∈ O :=
    fun n => w145313 O _ (Q.map (algebraMap (MvPolynomial ι w687479) Ω)) G
      ((minpoly.monic w350021).map _) (by rw [← w967377, hQ, Polynomial.map_mul]) (fun n => w868228 _ (w568790 n)) w308160 hl n
  have w768197 : ∀ n, ((minpoly (MvPolynomial ι w687479) a).map (algebraMap (MvPolynomial ι w687479) Ω)).coeff n ∈ B := by
    intro n
    have h1 := hFc n
    rw [Polynomial.coeff_map, ham] at h1 ⊢
    exact w178003 V t _ ((w679374 V O hO t w107972 _).1
      ((ValuationSubring.valuation_le_one_iff _ _).2 h1))
  set F' := (minpoly (MvPolynomial ι w687479) a).map (algebraMap (MvPolynomial ι w687479) Ω) with hF'
  have hsub : (↑F'.coeffs : Set Ω) ⊆ B := by
    intro c hc
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    exact w768197 n
  refine ⟨F'.toSubring B hsub, (Polynomial.monic_toSubring _ _ _).2 ((minpoly.monic w350021).map _), ?_⟩
  have e2 : (algebraMap B Ω) = B.subtype := rfl
  rw [e2, ← Polynomial.eval_map, Polynomial.map_toSubring, hF', Polynomial.eval_map, ← Polynomial.aeval_def,
    minpoly.aeval]

theorem w326036 {Ω ι : Type} [Field Ω] [Algebra w687479 Ω] [IsAlgClosed Ω] [Fintype ι] (V : ValuationSubring w687479)
    {t : ι → Ω} (ht : AlgebraicIndependent w687479 t) {a : Ω} (ha : IsIntegral (Algebra.adjoin w687479 (Set.range t)) a)
    (h : ∀ W : ValuationSubring Ω, w360382 V W t → a ∈ W) :
    IsIntegral (Subring.closure (algebraMap w687479 Ω '' V ∪ Set.range t)) a := by
  classical
  obtain ⟨O, hO, w107972⟩ := w776436 V t ht
  set B := Subring.closure (algebraMap w687479 Ω '' V ∪ Set.range t) with hB
  have w868228 := w743440 V O hO t w107972
  by_contra hni
  have ha0 : a ≠ 0 := by rintro rfl; exact hni isIntegral_zero
  let w994948 : B →+* O := B.subtype.codRestrict O (fun y => w868228 y y.2)
  let P0 : Ideal B := (IsLocalRing.maximalIdeal O).comap w994948
  have hP0 : ∀ y : B, y ∈ P0 ↔ O.valuation (y : Ω) < 1 := fun y => by
    show w994948 y ∈ IsLocalRing.maximalIdeal O ↔ _
    rw [ValuationSubring.valuation_lt_one_iff]
    rfl
  let w669257 := LocalSubring.ofPrime B P0
  have w110998 : B ≤ w669257.toSubring := LocalSubring.le_ofPrime B P0
  have hS1 : ∀ y : B, y ∉ P0 → O.valuation (y : Ω) = 1 := fun y hy =>
    le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 (w868228 _ y.2))
      (not_lt.1 fun h' => hy ((hP0 y).2 h'))
  have w261704 : ∀ r : w669257.toSubring, (r : Ω) ∈ O := by
    intro r
    obtain ⟨⟨y, s⟩, w336925⟩ := IsLocalization.surj P0.primeCompl r
    have e : (r : Ω) * ((s : B) : Ω) = (y : Ω) := congrArg Subtype.val w336925
    rw [← ValuationSubring.valuation_le_one_iff]
    have h1 := congrArg O.valuation e
    rw [map_mul, hS1 s s.2, mul_one] at h1
    rw [h1]
    exact (ValuationSubring.valuation_le_one_iff _ _).2 (w868228 _ y.2)
  have hinv : ∀ r : w669257.toSubring, IsUnit r → ∃ s : w669257.toSubring, (r : Ω) * (s : Ω) = 1 := by
    rintro r ⟨u, rfl⟩
    exact ⟨((u⁻¹ : w669257.toSubringˣ) : w669257.toSubring), congrArg Subtype.val u.mul_inv⟩
  have w303162 : ∀ r : w669257.toSubring, IsUnit r → (r : Ω)⁻¹ ∈ O := by
    intro r hr
    obtain ⟨s, hs⟩ := hinv r hr
    rw [inv_eq_of_mul_eq_one_right hs]
    exact w261704 s
  let _ : Invertible a⁻¹ := invertibleOfNonzero (inv_ne_zero ha0)
  let B' := Algebra.adjoin w669257.toSubring {a⁻¹}
  let xinv : B' := ⟨a⁻¹, Algebra.subset_adjoin rfl⟩
  by_cases htop : (IsLocalRing.maximalIdeal w669257.toSubring).map (algebraMap w669257.toSubring B') ⊔
      Ideal.span {xinv} = ⊤
  · obtain ⟨p, hp, hpx⟩ := Algebra.exists_aeval_invOf_eq_zero_of_idealMap_adjoin_sup_span_eq_top (a⁻¹) _
      (IsLocalRing.maximalIdeal.isMaximal w669257.toSubring).ne_top htop
    have H : IsUnit p.leadingCoeff := of_not_not fun h ↦ by simpa using sub_mem h hp
    have hpa : Polynomial.aeval a p = 0 := by simpa [invOf_eq_inv] using hpx
    obtain ⟨b, hb, w305340⟩ := IsLocalization.integerNormalization_spec P0.primeCompl p
    set w309457 := IsLocalization.integerNormalization P0.primeCompl p
    let G : Polynomial Ω := w309457.map B.subtype
    have w415612 : G = Polynomial.C (b : Ω) * p.map w669257.toSubring.subtype := by
      ext n
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_map]
      have := congrArg (fun q => q.coeff n) w305340
      simp only [Polynomial.coeff_map, Polynomial.coeff_smul] at this
      have := congrArg Subtype.val this
      rw [Algebra.smul_def] at this
      exact this
    have w568790 : ∀ n, G.coeff n ∈ B := fun n => by
      rw [Polynomial.coeff_map]
      exact (w309457.coeff n).2
    have hpe : Polynomial.eval a (p.map w669257.toSubring.subtype) = Polynomial.aeval a p := by
      rw [Polynomial.eval_map, Polynomial.aeval_def]
      rfl
    have w292498 : Polynomial.eval a G = 0 := by
      rw [w415612, Polynomial.eval_mul, Polynomial.eval_C, hpe, hpa, mul_zero]
    have hlc : G.leadingCoeff = (b : Ω) * (p.leadingCoeff : Ω) := by
      rw [w415612, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        Polynomial.leadingCoeff_map_of_injective w669257.toSubring.subtype_injective]
      rfl
    have hbu : IsUnit (algebraMap B w669257.toSubring b) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff w669257.toSubring P0 b).2 hb
    obtain ⟨w582664, w718680⟩ := hinv _ hbu
    obtain ⟨sp, w217862⟩ := hinv _ H
    have w055743 : (b : Ω) ≠ 0 := left_ne_zero_of_mul_eq_one w718680
    have hp0 : (p.leadingCoeff : Ω) ≠ 0 := left_ne_zero_of_mul_eq_one w217862
    refine hni (w202128 V ht ha O hO w107972 G w568790 w292498 ?_ ?_)
    · rw [hlc]; exact mul_ne_zero w055743 hp0
    · rw [hlc, mul_inv]
      exact O.mul_mem _ _ (w303162 _ hbu) (w303162 _ H)
  · obtain ⟨W, hW⟩ := Ideal.image_subset_nonunits_valuationSubring (A := B'.toSubring) _ htop
    have w437021 : a ∉ W := (W.inv_mem_nonunits_iff.mp
      (hW.2 ⟨_, le_sup_right (a := (IsLocalRing.maximalIdeal w669257.toSubring).map (algebraMap w669257.toSubring B'))
        (Ideal.subset_span rfl), rfl⟩)).resolve_left ha0
    apply w437021
    apply h W
    intro P hP
    have hmem : aeval t P ∈ B := w178003 V t P hP
    have w649654 : ∀ y ∈ w669257.toSubring, y ∈ W := fun y hy => hW.1 (B'.algebraMap_mem ⟨y, hy⟩)
    refine ⟨w649654 _ (w110998 hmem), ?_⟩
    rw [← w470944 V O hO t w107972 P hP]
    let y : B := ⟨aeval t P, hmem⟩
    change W.valuation (y : Ω) < 1 ↔ O.valuation (y : Ω) < 1
    rw [← hP0 y]
    constructor
    · intro w395006
      by_contra hy
      have hu : IsUnit (algebraMap B w669257.toSubring y) :=
        (IsLocalization.AtPrime.isUnit_to_map_iff w669257.toSubring P0 y).2 hy
      obtain ⟨s, hs⟩ := hinv _ hu
      have h3 := congrArg W.valuation hs
      rw [map_mul, map_one] at h3
      have h4 : W.valuation (s : Ω) ≤ 1 := (W.valuation_le_one_iff _).2 (w649654 _ s.2)
      have h5 : (1 : W.ValueGroup) ≤ W.valuation (y : Ω) := h3 ▸ mul_le_of_le_one_right' h4
      exact absurd w395006 (not_lt.2 h5)
    · intro hy
      have h1 : algebraMap B w669257.toSubring y ∈ IsLocalRing.maximalIdeal w669257.toSubring := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        exact ((IsLocalization.AtPrime.isUnit_to_map_iff w669257.toSubring P0 y).1 hu) hy
      have h2 := hW.2 ⟨_, le_sup_left (b := Ideal.span {xinv}) (Ideal.mem_map_of_mem _ h1), rfl⟩
      exact (W.mem_nonunits_iff).1 h2

variable (S : w911996 w687479)
theorem w927285 : v372819 fun V => (w945785 S V).IsPrime := by
  obtain ⟨θ, Δ, N, e, hc, -⟩ := w196662 S 0
  have hr : ∀ a, Δ * a ∈ S.I → a ∈ S.I := fun a ha =>
    (S.prime.mem_or_mem ha).resolve_left hc.ne
  obtain ⟨m, hm, h⟩ := v372819.v873474 (w289150.v040221 hc) (w810326 hr)
  refine ⟨m, hm, fun p hp w527694 V hV => ?_⟩
  obtain ⟨h1, h2⟩ := h p hp w527694 V hV
  rw [w889917]
  exact w289150.v113605 h1 h2
theorem w991111 {σ : Type} (V : ValuationSubring w687479) (Q : MvPolynomial σ V) :
    w296764 V (MvPolynomial.map V.subtype Q) = MvPolynomial.map (IsLocalRing.residue V) Q := by
  classical
  ext m
  have h1 : (w296764 V (MvPolynomial.map V.subtype Q)).coeff m = w657514 V ((MvPolynomial.map V.subtype Q).coeff m) := by
    unfold w296764
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      simp only [w657514, ZeroMemClass.zero_mem, ↓reduceDIte]
      exact (map_zero (IsLocalRing.residue V)).symm
  rw [h1, MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  simp [w657514]

theorem w395492 {σ : Type} (V : ValuationSubring w687479) {P : MvPolynomial σ w687479} (h : w600930 V P) :
    ∃ Q : MvPolynomial σ V, MvPolynomial.map V.subtype Q = P := by
  have : P ∈ Set.range (MvPolynomial.map (σ := σ) V.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨P.coeff m, h m⟩, rfl⟩
  exact this

theorem w591591 {σ : Type} (V : ValuationSubring w687479) (Q : MvPolynomial σ V) :
    w600930 V (MvPolynomial.map V.subtype Q) := by
  intro m
  rw [MvPolynomial.coeff_map]
  exact (Q.coeff m).2

theorem w972294 {σ ι : Type} (V : ValuationSubring w687479) (s : Finset ι)
    (a b : ι → MvPolynomial σ w687479) (ha : ∀ i ∈ s, w600930 V (a i)) (hb : ∀ i ∈ s, w600930 V (b i)) :
    w296764 V (∑ i ∈ s, a i * b i) = ∑ i ∈ s, w296764 V (a i) * w296764 V (b i) := by
  classical
  have key : ∀ i ∈ s, ∃ A B : MvPolynomial σ V, MvPolynomial.map V.subtype A = a i ∧
      MvPolynomial.map V.subtype B = b i := fun i hi =>
    let ⟨A, hA⟩ := w395492 V (ha i hi)
    let ⟨B, hB⟩ := w395492 V (hb i hi)
    ⟨A, B, hA, hB⟩
  choose! A B hA hB using key
  have e1 : ∑ i ∈ s, a i * b i = MvPolynomial.map V.subtype (∑ i ∈ s, A i * B i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, hA i hi, hB i hi]
  rw [e1, w991111, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_mul, ← hA i hi, ← hB i hi, w991111, w991111]

theorem w079969 {k A : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    (hA : Algebra.trdeg k A < Cardinal.aleph0) (Q : Ideal A) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    Algebra.trdeg k (A ⧸ Q) < Algebra.trdeg k A := by
  have hle : Algebra.trdeg k (A ⧸ Q) ≤ Algebra.trdeg k A :=
    trdeg_le_of_surjective (Ideal.Quotient.mkₐ k Q) Ideal.Quotient.mk_surjective
  refine lt_of_le_of_ne hle fun heq => ?_
  have : FaithfulSMul k (A ⧸ Q) :=
    (faithfulSMul_iff_algebraMap_injective k (A ⧸ Q)).mpr (algebraMap k (A ⧸ Q)).injective
  obtain ⟨ι, w698452, hxb⟩ := exists_isTranscendenceBasis' k (A ⧸ Q)
  have hcard : Cardinal.mk ι = Algebra.trdeg k (A ⧸ Q) := hxb.cardinalMk_eq_trdeg
  have hfin : Finite ι := Cardinal.lt_aleph0_iff_finite.mp (hcard ▸ heq ▸ hA)
  choose x hx using fun i => Ideal.Quotient.mk_surjective (I := Q) (w698452 i)
  have hcomp : (Ideal.Quotient.mkₐ k Q) ∘ x = w698452 := funext fun i => hx i
  have hxi : AlgebraicIndependent k x :=
    AlgebraicIndependent.of_comp (Ideal.Quotient.mkₐ k Q) (by rw [hcomp]; exact hxb.1)
  have hbasis : IsTranscendenceBasis k x :=
    hxi.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [← heq, hcard])
  have halg := hbasis.isAlgebraic
  obtain ⟨a, w468052, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQ
  obtain ⟨p, hp0, hpa⟩ := halg.isAlgebraic a
  obtain ⟨q, hpq, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  simp only [map_zero, sub_zero] at hpq hq
  have w190203 : q.coeff 0 ≠ 0 := fun h => hq (Polynomial.X_dvd_iff.mpr h)
  have hqa : Polynomial.aeval a q = 0 := by
    rw [hpq, map_mul, map_pow, Polynomial.aeval_X] at hpa
    exact (mul_eq_zero.mp hpa).resolve_left (pow_ne_zero _ ha0)
  have w645461 : ((q.coeff 0 : Algebra.adjoin k (Set.range x)) : A) ∈ Q := by
    have h2 := congrArg (Polynomial.aeval a) (Polynomial.X_mul_divX_add q)
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hqa] at h2
    have h3 : algebraMap (Algebra.adjoin k (Set.range x)) A (q.coeff 0) = -(a * Polynomial.aeval a q.divX) :=
      eq_neg_of_add_eq_zero_right h2
    have h4 : ((q.coeff 0 : Algebra.adjoin k (Set.range x)) : A) =
        algebraMap (Algebra.adjoin k (Set.range x)) A (q.coeff 0) := rfl
    rw [h4, h3]
    exact Q.neg_mem (Q.mul_mem_right _ w468052)
  have w911673 : ∀ z ∈ Algebra.adjoin k (Set.range x), ∃ P : MvPolynomial ι k, MvPolynomial.aeval x P = z := by
    intro z hz
    rw [Algebra.adjoin_range_eq_range_aeval] at hz
    exact hz
  obtain ⟨P, hP⟩ := w911673 _ (q.coeff 0).2
  have hP0 : P ≠ 0 := by
    rintro rfl
    apply w190203
    apply Subtype.ext
    rw [← hP, map_zero]
    rfl
  apply hP0
  have h5 : MvPolynomial.aeval w698452 P = 0 := by
    have h7 : (Ideal.Quotient.mkₐ k Q).comp (MvPolynomial.aeval x) = MvPolynomial.aeval w698452 :=
      MvPolynomial.algHom_ext fun i => by simp [← hx i]
    rw [← h7, AlgHom.comp_apply, hP, Ideal.Quotient.mkₐ_eq_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr w645461
  exact hxb.1 (h5.trans (map_zero _).symm)

theorem w477172 {k σ : Type} [Field k] [Fintype σ] {P D : Ideal (MvPolynomial σ k)}
    [P.IsPrime] [D.IsPrime] (hle : P ≤ D) (w713276 : P ≠ D) :
    Algebra.trdeg k (MvPolynomial σ k ⧸ D) < Algebra.trdeg k (MvPolynomial σ k ⧸ P) := by
  have hA : Algebra.trdeg k (MvPolynomial σ k ⧸ P) < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  have hQ : (D.map (Ideal.Quotient.mkₐ k P)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
      intro z hz
      rw [RingHom.mem_ker] at hz
      exact hle (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  have w307765 : D.map (Ideal.Quotient.mkₐ k P) ≠ ⊥ := by
    obtain ⟨d, w811978, hdP⟩ : ∃ d ∈ D, d ∉ P := by
      by_contra hc
      push Not at hc
      exact w713276 (le_antisymm hle hc)
    intro hb
    have : Ideal.Quotient.mkₐ k P d ∈ D.map (Ideal.Quotient.mkₐ k P) := Ideal.mem_map_of_mem _ w811978
    rw [hb, Ideal.mem_bot, Ideal.Quotient.mkₐ_eq_mk] at this
    exact hdP (Ideal.Quotient.eq_zero_iff_mem.mp this)
  have h := w079969 hA _ w307765
  rwa [(DoubleQuot.quotQuotEquivQuotOfLEₐ k hle).trdeg_eq] at h

theorem w292290 {k : Type} [Field k] (w753068 : w593071 k) :
    Algebra.trdeg k (w753068.R ⧸ w753068.I) ≤ w753068.n := by
  have hprime := w753068.prime
  let s : Set (w753068.R ⧸ w753068.I) := Set.range fun a : Fin w753068.n => Ideal.Quotient.mk w753068.I (X (Sum.inl a))
  let w691908 := Algebra.adjoin k s
  have hgen : ∀ i : w753068.ι, IsIntegral w691908 (Ideal.Quotient.mk w753068.I (X i)) := by
    rintro (a | j)
    · exact isIntegral_algebraMap (R := w691908) (x := ⟨_, Algebra.subset_adjoin ⟨a, rfl⟩⟩)
    · obtain ⟨χ, w295639, hχ⟩ := w753068.integral j
      let φ : MvPolynomial (Fin w753068.n) k →+* w691908 :=
        (MvPolynomial.aeval fun a : Fin w753068.n => (⟨_, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : w691908)).toRingHom
      have hφ : (algebraMap w691908 (w753068.R ⧸ w753068.I)).comp φ =
          (Ideal.Quotient.mk w753068.I).comp (rename Sum.inl : MvPolynomial (Fin w753068.n) k →ₐ[k] w753068.R).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp [φ]
          rfl
        · intro a
          simp [φ]
      refine ⟨χ.map φ, w295639.map φ, ?_⟩
      rw [Polynomial.eval₂_map, hφ, ← Polynomial.hom_eval₂]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hχ
  have hint : Algebra.IsIntegral w691908 (w753068.R ⧸ w753068.I) := by
    constructor
    intro z
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction P using MvPolynomial.induction_on with
    | C c =>
      have : Ideal.Quotient.mk w753068.I (C c) = algebraMap w691908 (w753068.R ⧸ w753068.I) (algebraMap k w691908 c) := rfl
      rw [this]
      exact isIntegral_algebraMap
    | add P Q hP hQ => rw [map_add]; exact hP.add hQ
    | mul_X P i hP => rw [map_mul]; exact hP.mul (hgen i)
  have : Algebra.IsAlgebraic w691908 (w753068.R ⧸ w753068.I) := inferInstance
  calc Algebra.trdeg k (w753068.R ⧸ w753068.I) ≤ Cardinal.mk s := Algebra.IsAlgebraic.trdeg_le_cardinalMk k s
    _ ≤ Cardinal.mk (Fin w753068.n) := Cardinal.mk_range_le
    _ = w753068.n := Cardinal.mk_fin _

theorem w964088 {k : Type} [Field k] (w753068 : w593071 k) {f : w753068.R} (hf : f ∉ w753068.I) {D : Ideal w753068.R}
    (hD : w753068.v445937 D) (w162464 : f ∈ D) : D ∈ (w753068.I ⊔ Ideal.span {f}).minimalPrimes := by
  obtain ⟨w238492, hID, w592256⟩ := hD
  refine ⟨⟨w238492, sup_le hID ((Ideal.span_singleton_le_iff_mem D).mpr w162464)⟩, ?_⟩
  rintro P ⟨hPp, hIP⟩ w883164
  by_contra w758293
  have w713276 : P ≠ D := fun h => w758293 (h ▸ le_refl P)
  have w989427 : w753068.I ≤ P := le_trans le_sup_left hIP
  have hfP : f ∈ P := hIP (Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))
  have hne' : w753068.I ≠ P := fun h => hf (h ▸ hfP)
  have hp := w753068.prime
  have h1 := w477172 w883164 w713276
  have h2 := w477172 w989427 hne'
  have h3 := w292290 w753068
  have hc : Algebra.trdeg k (w753068.R ⧸ P) < Cardinal.aleph0 := lt_of_lt_of_le h2 (le_trans h3 (Cardinal.natCast_lt_aleph0).le)
  obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.mp hc
  have hc' : Algebra.trdeg k (w753068.R ⧸ D) < Cardinal.aleph0 := lt_trans h1 hc
  obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.mp hc'
  have w120835 : Algebra.trdeg k (w753068.R ⧸ w753068.I) < Cardinal.aleph0 := lt_of_le_of_lt h3 (Cardinal.natCast_lt_aleph0)
  obtain ⟨c, hcc⟩ := Cardinal.lt_aleph0.mp w120835
  rw [ha, hb] at h1
  rw [hb, hcc] at h2
  rw [hcc] at h3
  rw [ha] at w592256
  norm_cast at h1 h2 h3 w592256
  omega

theorem w199117 {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (w753068 : w593071 k) {f : w753068.R}
    (hf : f ∉ w753068.I) : ∃ g ∈ Ideal.span {Δ : w753068.R | ∃ (u : Fin w753068.n → w753068.R) (θ : w753068.R) (N : ℕ), w289150 w753068.I u θ Δ N},
      ∀ D, w753068.v445937 D → f ∈ D → g ∉ D := by
  classical
  set T : Set w753068.R := {Δ : w753068.R | ∃ (u : Fin w753068.n → w753068.R) (θ : w753068.R) (N : ℕ), w289150 w753068.I u θ Δ N}
  set Qs : Set (Ideal w753068.R) := {D | D ∈ (w753068.I ⊔ Ideal.span {f}).minimalPrimes ∧ w753068.v445937 D}
  have hQs : Qs.Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ (w753068.I ⊔ Ideal.span {f})).subset fun D hD => hD.1
  have hnot : ∀ D ∈ Qs, ¬ Ideal.span T ≤ D := by
    intro D hD hle
    obtain ⟨u, θ, Δ, N, hch, hΔ⟩ := w134673 w753068 hD.2
    exact hΔ (hle (Ideal.subset_span ⟨u, θ, N, hch⟩))
  have hav : ∃ g ∈ Ideal.span T, ∀ D ∈ Qs, g ∉ D := by
    by_contra hc
    push Not at hc
    have hsub : (Ideal.span T : Set w753068.R) ⊆ ⋃ D ∈ (hQs.toFinset : Set (Ideal w753068.R)), (id D : Set w753068.R) := by
      intro z hz
      obtain ⟨D, hD, w201816⟩ := hc z hz
      exact Set.mem_biUnion (by simpa using hD) w201816
    obtain ⟨D, hD, hle⟩ := (Ideal.subset_union_prime (f := id) ⊥ ⊥
      (fun D hD _ _ => (by simpa using hD : D ∈ Qs).2.1)).mp hsub
    exact hnot D (by simpa using hD) hle
  obtain ⟨g, hg, w003901⟩ := hav
  exact ⟨g, hg, fun D hD w162464 => w003901 D ⟨w964088 w753068 hf hD w162464, hD⟩⟩

theorem w561917 {κ σ : Type} [Field κ] [Fintype σ] (J : Ideal (MvPolynomial σ κ)) [J.IsPrime]
    {Δ : MvPolynomial σ κ}
    (h : ∃ (n : ℕ) (u : Fin n → MvPolynomial σ κ) (θ : MvPolynomial σ κ) (N : ℕ), w289150 J u θ Δ N)
    (c : FractionRing (MvPolynomial σ κ ⧸ J)) (hc : IsIntegral (MvPolynomial σ κ ⧸ J) c) :
    Ideal.Quotient.mk J Δ • c ∈ (algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J))).range := by
  let y : σ → (FractionRing (MvPolynomial σ κ ⧸ J)) := fun i => algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J)) (Ideal.Quotient.mk J (X i))
  have w883883 : ∀ P, MvPolynomial.aeval y P = algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J)) (Ideal.Quotient.mk J P) := by
    intro P
    have e : (IsScalarTower.toAlgHom κ (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J))).comp (Ideal.Quotient.mkₐ κ J) = MvPolynomial.aeval y :=
      MvPolynomial.algHom_ext fun i => by rw [MvPolynomial.aeval_X]; rfl
    rw [← e]
    rfl
  have hidl : w001567 κ y = J := by
    ext P
    rw [w001567, RingHom.mem_ker, w883883,
      IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hadj : ∀ z, z ∈ Algebra.adjoin κ (Set.range y) ↔ z ∈ (algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J))).range := by
    intro z
    rw [Algebra.adjoin_range_eq_range_aeval]
    constructor
    · rintro ⟨P, rfl⟩
      exact ⟨Ideal.Quotient.mk J P, (w883883 P).symm⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact ⟨P, w883883 P⟩
  have hcF : c ∈ IntermediateField.adjoin κ (Set.range y) := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := (MvPolynomial σ κ ⧸ J)) c
    have hs : ∀ x : (MvPolynomial σ κ ⧸ J), algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J)) x ∈ IntermediateField.adjoin κ (Set.range y) := fun x =>
      IntermediateField.algebra_adjoin_le_adjoin κ _ ((hadj _).mpr ⟨x, rfl⟩)
    exact div_mem (hs a) (hs b)
  have w906234 : IsIntegral (Algebra.adjoin κ (Set.range y)) c := by
    let φ : (MvPolynomial σ κ ⧸ J) →+* Algebra.adjoin κ (Set.range y) :=
      (algebraMap (MvPolynomial σ κ ⧸ J) (FractionRing (MvPolynomial σ κ ⧸ J))).codRestrict (Algebra.adjoin κ (Set.range y)) (fun b => (hadj _).mpr ⟨b, rfl⟩)
    exact IsIntegral.map_of_comp_eq φ (RingHom.id (FractionRing (MvPolynomial σ κ ⧸ J))) (RingHom.ext fun b => rfl) hc
  obtain ⟨n, u, θ, N, hC⟩ := h
  have key := (hC.v966035 hidl).2 c hcF w906234
  rw [w883883] at key
  obtain ⟨b, hb⟩ := (hadj _).mp key
  exact ⟨b, by rw [hb, Algebra.smul_def]⟩

theorem w999973 {κ σ ι : Type} [Field κ] [Fintype σ] (J : Ideal (MvPolynomial σ κ)) [J.IsPrime]
    {f g : MvPolynomial σ κ} (hf : f ∉ J)
    (hfC : ∃ (n : ℕ) (u : Fin n → MvPolynomial σ κ) (θ : MvPolynomial σ κ) (N : ℕ), w289150 J u θ f N)
    (s : Finset ι) (a Δ : ι → MvPolynomial σ κ)
    (hΔ : ∀ i ∈ s, ∃ (n : ℕ) (u : Fin n → MvPolynomial σ κ) (θ : MvPolynomial σ κ) (N : ℕ), w289150 J u θ (Δ i) N)
    (hg : g = ∑ i ∈ s, a i * Δ i)
    (hreg : ∀ b, g * b ∈ J ⊔ Ideal.span {f} → b ∈ J ⊔ Ideal.span {f}) :
    IsIntegrallyClosed (MvPolynomial σ κ ⧸ J) := by
  refine w494260 (K := FractionRing (MvPolynomial σ κ ⧸ J)) (f := Ideal.Quotient.mk J f) (g := Ideal.Quotient.mk J g)
    (fun h => hf (Ideal.Quotient.eq_zero_iff_mem.mp h)) (fun c hc => ⟨w561917 J hfC c hc, ?_⟩) ?_
  · rw [hg, map_sum, Finset.sum_smul]
    refine Subring.sum_mem _ fun i hi => ?_
    obtain ⟨b, hb⟩ := w561917 J (hΔ i hi) c hc
    refine ⟨Ideal.Quotient.mk J (a i) * b, ?_⟩
    rw [map_mul, map_mul, mul_smul, ← hb, Algebra.smul_def]
  · intro x hx
    obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := hx
    obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq] at hy
    have h1 : g * x' ∈ J ⊔ Ideal.span {f} := by
      have : g * x' = (g * x' - f * y') + f * y' := by ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mem_sup_left hy)
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self f)))
    obtain ⟨j, hj, z, hz, w261566⟩ := Submodule.mem_sup.mp (hreg x' h1)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    refine ⟨Ideal.Quotient.mk J r, ?_⟩
    rw [← w261566, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hj, zero_add, map_mul, mul_comm]

theorem w142044 : v372819 fun V => IsIntegrallyClosed (MvPolynomial S.ι (w771037 V) ⧸ w945785 S V) := by
  classical
  obtain ⟨θ, f, N, e, hch, -⟩ := w196662 S 0
  have hf : f ∉ S.I := hch.ne
  obtain ⟨g, w060250, hg⟩ := w199117 S.tow593071 hf
  have hcol := w210511 S.tow593071 hf hg
  obtain ⟨w744651, w404670, w840688⟩ := Submodule.mem_span_finite_of_mem_span w060250
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp w840688
  have w348468 : ∀ t : w744651, ∃ (u : Fin S.n → S.R) (θ : S.R) (N : ℕ), w289150 S.I u θ (t : S.R) N := fun t => w404670 t.2
  choose u θ' N' w374706 using w348468
  obtain ⟨m, hm, H⟩ := ((((((w927285 S).v873474 (w135795 hf)).v873474 (w289150.v040221 hch)).v873474
    (v372819.all fun t : w744651 => w289150.v040221 (w374706 t))).v873474 (v372819.all fun t : w744651 => v372819.w554971 (c t))).v873474
    (v372819.all fun t : w744651 => v372819.w554971 (t : S.R))).v873474
    ((w810326 (J := S.I ⊔ Ideal.span {f}) (g := g) fun a ha => hcol a ha).v873474 (w881402 S.I f))
  refine ⟨m, hm, fun p hp w527694 V hV => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨hprime, -, w118556⟩, w874781⟩, w187296⟩, hvc⟩, hvt⟩, hreg, hsup⟩ := H p hp w527694 V hV
  rw [w889917] at hprime ⊢
  have w043565 : w296764 V g = ∑ t ∈ w744651, w296764 V (c t) * w296764 V t := by
    rw [← hc]
    simp only [smul_eq_mul]
    exact w972294 V w744651 c id (fun t ht => hvc ⟨t, ht⟩) (fun t ht => hvt ⟨t, ht⟩)
  refine w999973 (w865197 V S.I) w118556 ⟨_, _, _, _, w874781⟩ w744651 (fun t => w296764 V (c t)) (fun t => w296764 V t)
    (fun t ht => ⟨_, _, _, _, w187296 ⟨t, ht⟩⟩) w043565 ?_
  rw [← hsup]
  exact hreg
theorem w240620 {ι : Type} (V : ValuationSubring w687479) (i : ι) :
    w296764 V (X i : MvPolynomial ι w687479) = X i := by
  classical
  have h1 : w657514 V 1 = 1 := by
    unfold w657514
    split_ifs with h
    exacts [map_one (IsLocalRing.residue V), absurd V.one_mem h]
  unfold w296764
  simp only [support_X, Finset.sum_singleton, coeff_X, ↓reduceIte, h1]
  rfl
theorem w659604 : v372819 fun V => ∀ h : w354130 S V, (w998770 S V h).w733139 := by
  obtain ⟨θ, Δ, N, e, hc, -⟩ := w196662 (k := w687479) S 0
  obtain ⟨m, hm, w264725⟩ := (w289150.v040221 hc).v873474 (v372819.w641148 (N * S.d ^ S.n))
  refine ⟨m, hm, fun p hp w527694 V hV hg => ?_⟩
  obtain ⟨hC, hB⟩ := w264725 p hp w527694 V hV
  intro q hq w190203 Ω _ _ (y : S.ι → Ω) hy
  have w500537 := (hC.v966035 (Ω := Ω) (y := y) hy).1
  have w990265 : (fun a : Fin S.n => aeval y (w296764 V ((bind₁ S.F)^[0] (X (Sum.inl a) : MvPolynomial S.ι w687479)))) =
      fun a => y (Sum.inl a) := by
    funext a
    rw [Function.iterate_zero, id, w240620, aeval_X]
  rw [w990265] at w500537
  change (IntermediateField.adjoin (w771037 V) (Set.range fun i => y (Sum.inl i))).relfinrank
    (IntermediateField.adjoin (w771037 V) (Set.range y)) * S.d ^ S.n < q
  rw [w500537]
  exact hB q hq w190203
theorem w479310 {σ : Type} (V : ValuationSubring w687479) (P : MvPolynomial σ w687479) (m : σ →₀ ℕ) :
    (w296764 V P).coeff m = w657514 V (P.coeff m) := by
  classical
  unfold w296764
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [mem_support_iff, not_not] at hm
    rw [hm]
    unfold w657514
    simp only [zero_mem, dite_true]
    exact (map_zero (IsLocalRing.residue V)).symm

theorem w455795 {σ : Type} (V : ValuationSubring w687479) (P : MvPolynomial σ V) :
    w296764 V (map (algebraMap V w687479) P) = map (IsLocalRing.residue V) P := by
  ext m
  rw [w479310, coeff_map, coeff_map]
  have hm : algebraMap V w687479 (P.coeff m) ∈ V := (P.coeff m).2
  simp only [w657514, hm, dite_true]
  rfl

theorem w717452 {σ : Type} (V : ValuationSubring w687479) (P : MvPolynomial σ w687479) (h : w600930 V P) :
    ∃ P' : MvPolynomial σ V, map (algebraMap V w687479) P' = P := by
  have : P ∈ Set.range (map (σ := σ) (algebraMap V w687479)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    rw [Finset.mem_coe, mem_coeffs_iff] at hc
    obtain ⟨n, -, rfl⟩ := hc
    exact ⟨⟨_, h n⟩, rfl⟩
  exact this

theorem w510074.v040221 {δ J} (h : w510074 S.tow593071 δ J) : v372819 fun V => w600930 V δ ∧ w600930 V J ∧
    ∀ h' : w354130 S V, w510074 (w998770 S V h') (w296764 V δ) (w296764 V J) := by
  obtain ⟨hδ, w513829, N, r, g, c, w368594, hg, hc⟩ := h
  have h1 := w135795 (J := S.I) hδ
  have h2 := w135795 (J := S.I) w513829
  have h3 := v372819.all fun a => v372819.all fun b => v372819.w554971 (N a b)
  have h4 := v372819.all fun s => v372819.w554971 (g s)
  have h5 := v372819.all fun b => v372819.all fun s => v372819.w554971 (c b s)
  have w911673 := v372819.all fun i => v372819.w554971 (S.F i)
  obtain ⟨m, hm, hq⟩ := ((((h1.v873474 h2).v873474 h3).v873474 h4).v873474 h5).v873474 w911673
  refine ⟨m, hm, fun p hp w527694 V hV => ?_⟩
  obtain ⟨⟨⟨⟨⟨⟨w165790, w145665⟩, w809457, w771071⟩, w753680⟩, w806244⟩, w427383⟩, w704305⟩ := hq p hp w527694 V hV
  refine ⟨w165790, w809457, fun h' => ⟨w145665, w771071, ?_⟩⟩
  obtain ⟨δ', rfl⟩ := w717452 V _ w165790
  choose N' hN' using fun a b => w717452 V (N a b) (w753680 a b)
  choose g' hg' using fun s => w717452 V (g s) (w806244 s)
  choose c' hc' using fun b s => w717452 V (c b s) (w427383 b s)
  choose F' hF' using fun i => w717452 V (S.F i) (w704305 i)
  have w240417 : N = (Matrix.of N').map (map (algebraMap V w687479)) := by
    funext a b
    exact (hN' a b).symm
  have eg : g = fun s => map (algebraMap V w687479) (g' s) := funext fun s => (hg' s).symm
  have w382967 : c = fun b s => map (algebraMap V w687479) (c' b s) := funext fun b => funext fun s => (hc' b s).symm
  subst w240417 eg w382967 w368594
  refine ⟨(Matrix.of N').map (map (IsLocalRing.residue V)), r, fun s => map (IsLocalRing.residue V) (g' s),
    fun b s => map (IsLocalRing.residue V) (c' b s), ?_, ?_, ?_⟩
  · rw [show ((Matrix.of N').map (map (algebraMap V w687479))).det = map (algebraMap V w687479) (Matrix.of N').det from
      (RingHom.map_det _ _).symm]
    exact (w455795 V _).trans (RingHom.map_det _ _)
  · intro s
    have hx : w296764 V (map (algebraMap V w687479) (g' s)) ∈ w945785 S V := Ideal.subset_span ⟨_, ⟨hg s, w806244 s⟩, rfl⟩
    rw [w455795] at hx
    exact hx
  · intro b₀ i₀
    obtain ⟨b, rfl⟩ : ∃ b : Fin S.n, b = b₀ := ⟨b₀, rfl⟩
    obtain ⟨i, rfl⟩ : ∃ i : S.ι, i = i₀ := ⟨i₀, rfl⟩
    have key := hc b i
    set E' : MvPolynomial S.ι V := δ' * pderiv i (F' (.inl b)) - Sum.elim (fun a => N' a b) (fun _ => 0) i -
      ∑ s, c' b s * pderiv i (g' s) with w745764
    have hmem : map (algebraMap V w687479) E' ∈ S.I := by
      convert key using 1
      rcases i with a | j <;> simp [E', pderiv_map, ← hF']
    have w145499 : w296764 V (map (algebraMap V w687479) E') ∈ w945785 S V :=
      Ideal.subset_span ⟨_, ⟨hmem, fun m => by rw [coeff_map]; exact SetLike.coe_mem _⟩, rfl⟩
    rw [w455795] at w145499
    have e1 : w296764 V (map (algebraMap V w687479) δ') = map (IsLocalRing.residue V) δ' := w455795 V δ'
    have e2 : w840385 S V (.inl b) = map (IsLocalRing.residue V) (F' (.inl b)) := by
      rw [w840385, ← hF' (.inl b)]
      exact w455795 V _
    show w296764 V (map (algebraMap V w687479) δ') * pderiv i (w840385 S V (.inl b)) -
      Sum.elim (fun a => ((Matrix.of N').map (map (IsLocalRing.residue V))) a b) (fun _ => 0) i -
      ∑ s, map (IsLocalRing.residue V) (c' b s) * pderiv i (map (IsLocalRing.residue V) (g' s)) ∈ w945785 S V
    rw [e1, e2]
    convert w145499 using 1
    rcases i with a | j <;> simp [E', pderiv_map]
theorem w891104 {σ Ω : Type} [Field Ω] [Algebra w687479 Ω] (V : ValuationSubring w687479) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap w687479 Ω c ∈ W) (P : MvPolynomial σ w687479) (hP : w600930 V P) (y : σ → Ω) (μ : W.ValueGroup)
    (hμ : 1 ≤ μ) (hy : ∀ i, W.valuation (y i) ≤ μ) : W.valuation (aeval y P) ≤ μ ^ P.totalDegree := by
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine Valuation.map_sum_le _ fun s hs => ?_
  rw [Valuation.map_mul]
  have h1 : W.valuation (algebraMap w687479 Ω (P.coeff s)) ≤ 1 :=
    (W.valuation_le_one_iff _).2 (hVW _ (hP s))
  have h2 : W.valuation (∏ i ∈ s.support, y i ^ s i) ≤ μ ^ P.totalDegree := by
    rw [map_prod]
    calc ∏ i ∈ s.support, W.valuation (y i ^ s i) ≤ ∏ i ∈ s.support, μ ^ s i := by
          refine Finset.prod_le_prod fun i _ => ?_
          rw [map_pow]
          exact pow_le_pow_left₀ zero_le (hy i) _
      _ = μ ^ (∑ i ∈ s.support, s i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ μ ^ P.totalDegree := pow_le_pow_right₀ hμ (MvPolynomial.le_totalDegree hs)
  calc W.valuation (algebraMap w687479 Ω (P.coeff s)) * W.valuation (∏ i ∈ s.support, y i ^ s i)
      ≤ 1 * μ ^ P.totalDegree := mul_le_mul' h1 h2
    _ = μ ^ P.totalDegree := one_mul _

theorem w230267 {σ Ω : Type} [Field Ω] [Algebra w687479 Ω] (V : ValuationSubring w687479) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap w687479 Ω c ∈ W) (P : MvPolynomial σ w687479) (hP : w600930 V P) (y : σ → Ω) (hy : ∀ i, y i ∈ W) :
    aeval y P ∈ W := by
  rw [← W.valuation_le_one_iff]
  have := w891104 V W hVW P hP y 1 le_rfl (fun i => (W.valuation_le_one_iff _).2 (hy i))
  simpa using this

theorem w183598 {Ω : Type} [Field Ω] [Algebra w687479 Ω] (V : ValuationSubring w687479) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap w687479 Ω c ∈ W) (y : S.ι → Ω) (hy : S.w662836 y) (j : Fin S.M) (e : ℕ)
    (a : ℕ → MvPolynomial (Fin S.n) w687479) (ha : ∀ k, (a k).IsHomogeneous k) (hav : ∀ k ≤ e, w600930 V (a k))
    (hrel : (X (Sum.inr j) : MvPolynomial S.ι w687479) ^ e +
      ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι w687479) ^ l ∈ S.I)
    (μ : W.ValueGroup) (hμ : 1 ≤ μ) (hb : ∀ i, W.valuation (y (Sum.inl i)) ≤ μ) : W.valuation (y (Sum.inr j)) ≤ μ := by
  by_contra hlt'
  have hlt := not_le.1 hlt'
  set x := y (Sum.inr j) with hx
  have hz : aeval y ((X (Sum.inr j) : MvPolynomial S.ι w687479) ^ e +
      ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι w687479) ^ l) = 0 := hy hrel
  simp only [map_add, map_sum, map_mul, map_pow, aeval_X, aeval_rename] at hz
  have hvx : 0 < W.valuation x := lt_of_le_of_lt zero_le hlt
  have hsum : W.valuation (∑ l ∈ Finset.range e, aeval (y ∘ Sum.inl) (a (e - l)) * x ^ l) < W.valuation (x ^ e) := by
    refine Valuation.map_sum_lt _ ?_ fun l hl => ?_
    · rw [map_pow]; exact pow_ne_zero _ hvx.ne'
    have hl' : l < e := Finset.mem_range.1 hl
    rw [map_mul, map_pow, map_pow]
    have hA : W.valuation (aeval (y ∘ Sum.inl) (a (e - l))) ≤ μ ^ (e - l) :=
      (w891104 V W hVW (a (e - l)) (hav _ (Nat.sub_le _ _)) _ μ hμ fun i => hb i).trans
        (pow_le_pow_right₀ hμ (ha (e - l)).totalDegree_le)
    have hB : μ ^ (e - l) < W.valuation x ^ (e - l) := pow_lt_pow_left₀ hlt zero_le (by omega)
    calc W.valuation (aeval (y ∘ Sum.inl) (a (e - l))) * W.valuation x ^ l
        ≤ μ ^ (e - l) * W.valuation x ^ l := by gcongr
      _ < W.valuation x ^ (e - l) * W.valuation x ^ l := mul_lt_mul_of_pos_right hB (pow_pos hvx _)
      _ = W.valuation x ^ e := by rw [← pow_add, Nat.sub_add_cancel hl'.le]
  have := Valuation.map_add_eq_of_lt_left W.valuation hsum
  rw [hz, map_zero, map_pow] at this
  exact (pow_ne_zero _ hvx.ne') this.symm

theorem w423411 {Ω : Type} [Field Ω] [Algebra w687479 Ω] (V : ValuationSubring w687479) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap w687479 Ω c ∈ W)
    (hint : ∀ j : Fin S.M, ∃ (e : ℕ) (a : ℕ → MvPolynomial (Fin S.n) w687479), (∀ k, (a k).IsHomogeneous k) ∧
      (∀ k ≤ e, w600930 V (a k)) ∧ (X (Sum.inr j) : MvPolynomial S.ι w687479) ^ e +
        ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι w687479) ^ l ∈ S.I)
    (w532567 : ∃ N : ℕ, S.d ≤ N ∧ ∀ i : Fin S.n, ∃ c : Fin S.n → MvPolynomial S.ι w687479,
      (∀ j, (c j).IsHomogeneous (N - S.d)) ∧ (∀ j, w600930 V (c j)) ∧
        (X (Sum.inl i) : MvPolynomial S.ι w687479) ^ N - ∑ j, c j * S.F (Sum.inl j) ∈ S.I)
    (y : S.ι → Ω) (hy : S.w662836 y) (h1 : ∃ a, 1 < W.valuation (y (Sum.inl a))) :
    ∃ b, 1 < W.valuation (S.v987712 y (Sum.inl b)) := by
  obtain ⟨a0, ha0⟩ := h1
  have : Nonempty (Fin S.n) := ⟨a0⟩
  obtain ⟨a1, w350689⟩ := Finite.exists_max fun a => W.valuation (y (Sum.inl a))
  set μ := W.valuation (y (Sum.inl a1)) with w795119
  have hμ1 : 1 < μ := lt_of_lt_of_le ha0 (w350689 a0)
  have w264725 : ∀ i : S.ι, W.valuation (y i) ≤ μ := by
    intro i
    rcases i with i | j
    · exact w350689 i
    · obtain ⟨e, a, ha, hav, hrel⟩ := hint j
      exact w183598 S V W hVW y hy j e a ha hav hrel μ hμ1.le w350689
  obtain ⟨N, w490760, hc⟩ := w532567
  obtain ⟨c, hch, w144612, hrel⟩ := hc a1
  by_contra hno
  have w670016 : ∀ b, W.valuation (S.v987712 y (Sum.inl b)) ≤ 1 := fun b => not_lt.1 fun hb => hno ⟨b, hb⟩
  have hz : aeval y ((X (Sum.inl a1) : MvPolynomial S.ι w687479) ^ N - ∑ j, c j * S.F (Sum.inl j)) = 0 := hy hrel
  simp only [map_sub, map_sum, map_mul, map_pow, aeval_X] at hz
  have heq : y (Sum.inl a1) ^ N = ∑ j, aeval y (c j) * aeval y (S.F (Sum.inl j)) := sub_eq_zero.1 hz
  have hle : W.valuation (∑ j, aeval y (c j) * aeval y (S.F (Sum.inl j))) ≤ μ ^ (N - S.d) := by
    refine Valuation.map_sum_le _ fun j _ => ?_
    rw [map_mul]
    have hA : W.valuation (aeval y (c j)) ≤ μ ^ (N - S.d) :=
      (w891104 V W hVW (c j) (w144612 j) y μ hμ1.le w264725).trans
        (pow_le_pow_right₀ hμ1.le (hch j).totalDegree_le)
    have hB : W.valuation (aeval y (S.F (Sum.inl j))) ≤ 1 := w670016 j
    calc W.valuation (aeval y (c j)) * W.valuation (aeval y (S.F (Sum.inl j))) ≤ μ ^ (N - S.d) * 1 := by gcongr
      _ = μ ^ (N - S.d) := mul_one _
  rw [← heq, map_pow] at hle
  have h2 := S.two_le
  have hlt : μ ^ (N - S.d) < μ ^ N := pow_lt_pow_right₀ hμ1 (by omega)
  exact absurd hle (not_le.2 hlt)

theorem w282622 {Ω : Type} [Field Ω] [Algebra w687479 Ω] (V : ValuationSubring w687479) (W : ValuationSubring Ω)
    (hVW : ∀ c ∈ V, algebraMap w687479 Ω c ∈ W)
    (hint : ∀ j : Fin S.M, ∃ (e : ℕ) (a : ℕ → MvPolynomial (Fin S.n) w687479), (∀ k, (a k).IsHomogeneous k) ∧
      (∀ k ≤ e, w600930 V (a k)) ∧ (X (Sum.inr j) : MvPolynomial S.ι w687479) ^ e +
        ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι w687479) ^ l ∈ S.I)
    (w532567 : ∃ N : ℕ, S.d ≤ N ∧ ∀ i : Fin S.n, ∃ c : Fin S.n → MvPolynomial S.ι w687479,
      (∀ j, (c j).IsHomogeneous (N - S.d)) ∧ (∀ j, w600930 V (c j)) ∧
        (X (Sum.inl i) : MvPolynomial S.ι w687479) ^ N - ∑ j, c j * S.F (Sum.inl j) ∈ S.I)
    (w : S.ι → Ω) (hw : S.w662836 w) (l : ℕ) (ht : ∀ a, S.v987712^[l] w (Sum.inl a) ∈ W) : ∀ i, w i ∈ W := by
  have key : ∀ (m : ℕ) (y : S.ι → Ω), S.w662836 y → (∃ a, 1 < W.valuation (y (Sum.inl a))) →
      ∃ b, 1 < W.valuation (S.v987712^[m] y (Sum.inl b)) := by
    intro m
    induction m with
    | zero => intro y _ h; simpa using h
    | succ m ih =>
      intro y hy h
      rw [Function.iterate_succ_apply]
      exact ih _ (w593071.w662836.v987712 hy) (w423411 S V W hVW hint w532567 y hy h)
  have hinl : ∀ a, W.valuation (w (Sum.inl a)) ≤ 1 := by
    intro a
    by_contra ha
    obtain ⟨b, hb⟩ := key l w hw ⟨a, not_le.1 ha⟩
    exact absurd ((W.valuation_le_one_iff _).2 (ht b)) (not_le.2 hb)
  intro i
  rw [← W.valuation_le_one_iff]
  rcases i with i | j
  · exact hinl i
  · obtain ⟨e, a, ha, hav, hrel⟩ := hint j
    exact w183598 S V W hVW w hw j e a ha hav hrel 1 le_rfl hinl


theorem w707853 {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (T : w593071 k) (z : T.ι → Ω) (hz : T.w662836 z)
    (hi : ∀ Q : MvPolynomial (Fin T.n) k, aeval (fun a => z (Sum.inl a)) Q = 0 → Q = 0) : T.v893965 z := by
  have := T.prime
  let _ : Algebra (MvPolynomial (Fin T.n) k) (MvPolynomial T.ι k ⧸ T.I) :=
    ((Ideal.Quotient.mk T.I).comp (rename Sum.inl : MvPolynomial (Fin T.n) k →ₐ[k] MvPolynomial T.ι k).toRingHom).toAlgebra
  have hA : ∀ Q : MvPolynomial (Fin T.n) k, algebraMap (MvPolynomial (Fin T.n) k) (MvPolynomial T.ι k ⧸ T.I) Q =
      Ideal.Quotient.mk T.I (rename Sum.inl Q) := fun Q => by
    rw [RingHom.algebraMap_toAlgebra]; rfl
  have : Algebra.IsIntegral (MvPolynomial (Fin T.n) k) (MvPolynomial T.ι k ⧸ T.I) := by
    constructor
    intro x
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction P using MvPolynomial.induction_on with
    | C c =>
      have h : Ideal.Quotient.mk T.I (C c) = algebraMap (MvPolynomial (Fin T.n) k) _ (C c) := by
        rw [hA, rename_C]
      rw [h]; exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul]; refine hp.mul ?_
      rcases i with a | j
      · have h : Ideal.Quotient.mk T.I (X (Sum.inl a)) = algebraMap (MvPolynomial (Fin T.n) k) _ (X a) := by
          rw [hA, rename_X]
        rw [h]; exact isIntegral_algebraMap
      · obtain ⟨χ, hm, hχ⟩ := T.integral j
        refine ⟨χ, hm, ?_⟩
        have h := Polynomial.hom_eval₂ χ (rename Sum.inl : MvPolynomial (Fin T.n) k →ₐ[k] MvPolynomial T.ι k).toRingHom
          (Ideal.Quotient.mk T.I) (X (Sum.inr j))
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hχ] at h
        rw [RingHom.algebraMap_toAlgebra]
        exact h.symm
  let f : (MvPolynomial T.ι k ⧸ T.I) →+* Ω := Ideal.Quotient.lift T.I (aeval z : MvPolynomial T.ι k →ₐ[k] Ω).toRingHom
    (fun a ha => (RingHom.mem_ker).1 (hz ha))
  have hf : ∀ P, f (Ideal.Quotient.mk T.I P) = aeval z P := fun P => by
    simp only [f, Ideal.Quotient.lift_mk]; rfl
  have w513829 : RingHom.ker f = ⊥ := by
    apply Ideal.eq_bot_of_under_eq_bot (R := MvPolynomial (Fin T.n) k)
    rw [eq_bot_iff]
    intro Q hQ
    have hQ' : f (algebraMap (MvPolynomial (Fin T.n) k) _ Q) = 0 := (RingHom.mem_ker).1 hQ
    rw [hA, hf, aeval_rename] at hQ'
    exact (Ideal.mem_bot).2 (hi Q hQ')
  refine le_antisymm (fun P hP => ?_) hz
  have h0 : f (Ideal.Quotient.mk T.I P) = 0 := by rw [hf]; exact (RingHom.mem_ker).1 hP
  have h1 : Ideal.Quotient.mk T.I P ∈ RingHom.ker f := (RingHom.mem_ker).2 h0
  rw [w513829, Ideal.mem_bot] at h1
  exact Ideal.Quotient.eq_zero_iff_mem.mp h1


theorem w878741 (V : ValuationSubring w687479) : w657514 V 0 = 0 := by
  unfold w657514
  split_ifs with h
  · exact map_zero _
  · rfl

theorem w951922 (V : ValuationSubring w687479) (c : V) : w657514 V (c : w687479) = IsLocalRing.residue V c := by
  unfold w657514
  split_ifs with h
  · rfl
  · exact absurd c.2 h

theorem w582766 {Ω : Type} [Field Ω] (W : ValuationSubring Ω) (x : W) :
    w302740 W (x : Ω) = IsLocalRing.residue W x := by
  unfold w302740
  split_ifs with h
  · rfl
  · exact absurd x.2 h

theorem w723388 {Ω : Type} [Field Ω] (W : ValuationSubring Ω) (x : Ω) (hx : x ∈ W) :
    w302740 W x = 0 ↔ W.valuation x < 1 := by
  rw [show x = ((⟨x, hx⟩ : W) : Ω) from rfl, w582766, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]

theorem w101822 {σ : Type} (V : ValuationSubring w687479) (P : MvPolynomial σ w687479) (m : σ →₀ ℕ) :
    (w296764 V P).coeff m = w657514 V (P.coeff m) := by
  classical
  unfold w296764
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, w878741]

theorem w874994 {σ : Type} (V : ValuationSubring w687479) (Q : MvPolynomial σ (w771037 V)) :
    ∃ P : MvPolynomial σ w687479, w600930 V P ∧ w296764 V P = Q := by
  classical
  have hs : ∀ r : w771037 V, ∃ c : V, IsLocalRing.residue V c = r := fun r => IsLocalRing.residue_surjective r
  choose L hL using hs
  refine ⟨∑ m ∈ Q.support, monomial m ((L (Q.coeff m) : V) : w687479), ?_, ?_⟩
  · intro m
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs
    · exact (L _).2
    · exact V.zero_mem
  · ext m
    rw [w101822, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rw [w951922, hL]
    · rw [w878741]
      exact (MvPolynomial.notMem_support_iff.mp h).symm

theorem w870853 {σ Ω : Type} [Field Ω] [Algebra w687479 Ω] (V : ValuationSubring w687479) (W : ValuationSubring Ω)
    (φ : w771037 V →+* IsLocalRing.ResidueField W)
    (hφ : ∀ c ∈ V, algebraMap w687479 Ω c ∈ W ∧ φ (w657514 V c) = w302740 W (algebraMap w687479 Ω c))
    (P : MvPolynomial σ w687479) (hP : w600930 V P) (y : σ → Ω) (hy : ∀ i, y i ∈ W) :
    eval₂ φ (fun i => w302740 W (y i)) (w296764 V P) = w302740 W (aeval y P) := by
  classical
  have hx : aeval y P = ((∑ m ∈ P.support, (⟨algebraMap w687479 Ω (P.coeff m), (hφ _ (hP m)).1⟩ : W) *
      ∏ i ∈ m.support, (⟨y i, hy i⟩ : W) ^ m i : W) : Ω) := by
    rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
    push_cast
    rfl
  rw [hx, w582766]
  unfold w296764
  rw [map_sum, MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.eval₂_monomial, map_mul, map_prod]
  congr 1
  · exact (hφ _ (hP m)).2.trans (w582766 W ⟨_, (hφ _ (hP m)).1⟩)
  · unfold Finsupp.prod
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow]
    exact congrArg (· ^ m i) (w582766 W ⟨y i, hy i⟩)
theorem w535442 (V : ValuationSubring w687479) (h : w354130 S V) {Ω : Type} [Field Ω] [Algebra w687479 Ω]
    (W : ValuationSubring Ω) (w : S.ι → Ω) (l : ℕ) (hw : S.w662836 w)
    (hG : w360382 V W (fun a => S.v987712^[l] w (.inl a)))
    (hint : ∀ j : Fin S.M, ∃ (e : ℕ) (a : ℕ → MvPolynomial (Fin S.n) w687479), (∀ k, (a k).IsHomogeneous k) ∧
      (∀ k ≤ e, w600930 V (a k)) ∧ (X (Sum.inr j) : MvPolynomial S.ι w687479) ^ e +
        ∑ l ∈ Finset.range e, rename Sum.inl (a (e - l)) * (X (Sum.inr j) : MvPolynomial S.ι w687479) ^ l ∈ S.I)
    (w532567 : ∃ N : ℕ, S.d ≤ N ∧ ∀ i : Fin S.n, ∃ c : Fin S.n → MvPolynomial S.ι w687479,
      (∀ j, (c j).IsHomogeneous (N - S.d)) ∧ (∀ j, w600930 V (c j)) ∧
        (X (Sum.inl i) : MvPolynomial S.ι w687479) ^ N - ∑ j, c j * S.F (Sum.inl j) ∈ S.I) :
    w736977 S V W w := by
  classical
  have := w695602 V
  have hC : ∀ c ∈ V, algebraMap w687479 Ω c ∈ W ∧ (W.valuation (algebraMap w687479 Ω c) < 1 ↔ w657514 V c = 0) := by
    intro c hc
    have w731994 : w600930 V (C c : MvPolynomial (Fin S.n) w687479) := by
      intro m
      rw [coeff_C]
      split_ifs
      · exact hc
      · exact V.zero_mem
    obtain ⟨h1, h2⟩ := hG _ w731994
    rw [aeval_C] at h1 h2
    refine ⟨h1, h2.trans ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
    · have := congrArg (fun Q => Q.coeff 0) h0
      simpa [w101822] using this
    · ext m
      rw [w101822, coeff_C]
      split_ifs
      · simp [h0]
      · simp [w878741]
  have hVW : ∀ c ∈ V, algebraMap w687479 Ω c ∈ W := fun c hc => (hC c hc).1
  have w293587 : ∀ i, w i ∈ W := by
    refine w282622 S V W hVW hint w532567 w hw l fun a => ?_
    have w731994 : w600930 V (X a : MvPolynomial (Fin S.n) w687479) := by
      intro m
      rw [show (X a : MvPolynomial (Fin S.n) w687479) = monomial (Finsupp.single a 1) 1 from rfl, coeff_monomial]
      split_ifs
      · exact V.one_mem
      · exact V.zero_mem
    simpa using (hG _ w731994).1
  let w638097 : V →+* W := ((algebraMap w687479 Ω).comp V.subtype).codRestrict W fun c => hVW c c.2
  let φ : w771037 V →+* IsLocalRing.ResidueField W :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal V) ((IsLocalRing.residue W).comp w638097) fun c hc => by
      rw [RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
      refine ((hC c c.2).2).2 ?_
      rw [w951922, IsLocalRing.residue_eq_zero_iff]
      exact hc
  have hφ : ∀ c ∈ V, algebraMap w687479 Ω c ∈ W ∧ φ (w657514 V c) = w302740 W (algebraMap w687479 Ω c) := by
    intro c hc
    refine ⟨hVW c hc, ?_⟩
    rw [show c = ((⟨c, hc⟩ : V) : w687479) from rfl, w951922]
    rw [show algebraMap w687479 Ω ((⟨c, hc⟩ : V) : w687479) = ((w638097 ⟨c, hc⟩ : W) : Ω) from rfl, w582766]
    rfl
  let _ : Algebra (w771037 V) (IsLocalRing.ResidueField W) := φ.toAlgebra
  have w548221 : ∀ {σ : Type} (P : MvPolynomial σ w687479), w600930 V P → ∀ y : σ → Ω, (∀ i, y i ∈ W) →
      aeval (fun i => w302740 W (y i)) (w296764 V P) = w302740 W (aeval y P) := by
    intro σ P hP y hy
    rw [aeval_def, RingHom.algebraMap_toAlgebra]
    exact w870853 V W φ hφ P hP y hy
  have w594925 : ∀ j i, S.v987712^[j] w i ∈ W := by
    intro j
    induction j with
    | zero => simpa using w293587
    | succ j ih =>
      intro i
      rw [Function.iterate_succ_apply']
      exact w230267 V W hVW _ (h.coef i) _ ih
  let T := w998770 S V h
  let w821038 : T.ι → IsLocalRing.ResidueField W := fun i => w302740 W (w i)
  have w453135 : ∀ j, T.v987712^[j] w821038 = fun i => w302740 W (S.v987712^[j] w i) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      funext i
      exact w548221 (S.F i) (h.coef i) _ (w594925 j)
  have w408410 : T.w662836 w821038 := by
    show w945785 S V ≤ w001567 (w771037 V) w821038
    refine Ideal.span_le.2 ?_
    rintro _ ⟨Q, ⟨w687786, w656565⟩, rfl⟩
    show aeval (fun i => w302740 W (w i)) (w296764 V Q) = 0
    rw [w548221 Q w656565 w w293587, (RingHom.mem_ker).1 (hw w687786)]
    exact (w723388 W 0 W.zero_mem).2 (by simp)
  have w279784 : ∀ j, T.w662836 (T.v987712^[j] w821038) := by
    intro j
    induction j with
    | zero => exact w408410
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact w593071.w662836.v987712 ih
  have w137131 : T.v893965 (T.v987712^[l] w821038) := by
    refine w707853 T _ (w279784 l) fun Q hQ => ?_
    obtain ⟨P, w161318, rfl⟩ := w874994 V Q
    refine ((hG P w161318).2).1 ?_
    have hz := w548221 P w161318 (fun a => S.v987712^[l] w (.inl a)) fun a => w594925 l _
    rw [w453135 l] at hQ
    exact (w723388 W _ (w230267 V W hVW P w161318 _ fun a => w594925 l _)).1 (hz.symm.trans hQ)
  have w319278 : T.v893965 w821038 := by
    have key : ∀ j (y : T.ι → IsLocalRing.ResidueField W), T.w662836 y → T.v893965 (T.v987712^[j] y) → T.v893965 y := by
      intro j
      induction j with
      | zero => intro y _ hy; exact hy
      | succ j ih =>
        intro y hy hg
        rw [Function.iterate_succ_apply] at hg
        exact (w593071.w906702 T hy).1 (ih _ (w593071.w662836.v987712 hy) hg)
    exact key l w821038 w408410 w137131
  refine ⟨w293587, fun P hP => ⟨fun hlt => ?_, fun hmem => ?_⟩⟩
  · have h0 : aeval (fun i => w302740 W (w i)) (w296764 V P) = 0 := by
      rw [w548221 P hP w w293587]
      exact (w723388 W _ (w230267 V W hVW P hP w w293587)).2 hlt
    have h1 : w296764 V P ∈ w001567 (w771037 V) w821038 := (RingHom.mem_ker).2 h0
    rw [w319278] at h1
    exact h1
  · have h1 : aeval (fun i => w302740 W (w i)) (w296764 V P) = 0 := (RingHom.mem_ker).1 (w408410 hmem)
    rw [w548221 P hP w w293587] at h1
    exact (w723388 W _ (w230267 V W hVW P hP w w293587)).1 h1

theorem w745509 : v372819 fun V => w354130 S V → ∀ (Ω : Type) [Field Ω] [Algebra w687479 Ω] (W : ValuationSubring Ω) (w : S.ι → Ω) (l : ℕ),
    S.w662836 w → w360382 V W (fun a => S.v987712^[l] w (.inl a)) → w736977 S V W w := by
  obtain ⟨_, w228820, w647803⟩ := w832839 S
  choose e a ha hrel using w228820
  obtain ⟨N, hN, hc⟩ := w647803
  choose c hch w651618 using hc
  have h1 : v372819 fun V => ∀ j : Fin S.M, ∀ k : Fin (e j + 1), w600930 V (a j k) :=
    v372819.all (q := fun j V => ∀ k : Fin (e j + 1), w600930 V (a j k)) fun j =>
      v372819.all (q := fun (k : Fin (e j + 1)) V => w600930 V (a j k)) fun k => v372819.w554971 _
  have h2 : v372819 fun V => ∀ i : Fin S.n, ∀ j : Fin S.n, w600930 V (c i j) :=
    v372819.all (q := fun i V => ∀ j : Fin S.n, w600930 V (c i j)) fun i =>
      v372819.all (q := fun j V => w600930 V (c i j)) fun j => v372819.w554971 _
  obtain ⟨m, hm, hq⟩ := v372819.v873474 h1 h2
  refine ⟨m, hm, fun p hp w527694 V hV w926297 Ω _ _ W w l hw hG => ?_⟩
  obtain ⟨hv1, w291978⟩ := hq p hp w527694 V hV
  exact w535442 S V w926297 W w l hw hG
    (fun j => ⟨e j, a j, ha j, fun k hk => hv1 j ⟨k, by omega⟩, hrel j⟩)
    ⟨N, hN, fun i => ⟨c i, hch i, w291978 i, w651618 i⟩⟩
theorem w328661 (V : ValuationSubring w687479) : w657514 V 0 = 0 := by
  unfold w657514
  rw [dif_pos V.zero_mem]
  exact map_zero _

theorem w647814 {ι : Type} (V : ValuationSubring w687479) (P : MvPolynomial ι w687479) (m : ι →₀ ℕ) :
    (w296764 V P).coeff m = w657514 V (P.coeff m) := by
  classical
  unfold w296764
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, w328661]

theorem w261119 {σ τ : Type} (V : ValuationSubring w687479) (f : σ → τ) (hf : Function.Injective f)
    (P : MvPolynomial σ w687479) : w296764 V (rename f P) = rename f (w296764 V P) ∧ (w600930 V P → w600930 V (rename f P)) := by
  have key : ∀ d : τ →₀ ℕ, (∃ u : σ →₀ ℕ, u.mapDomain f = d ∧ (rename f P).coeff d = P.coeff u ∧
      (rename f (w296764 V P)).coeff d = (w296764 V P).coeff u) ∨
      ((rename f P).coeff d = 0 ∧ (rename f (w296764 V P)).coeff d = 0) := by
    intro d
    by_cases h : ∃ u : σ →₀ ℕ, u.mapDomain f = d
    · obtain ⟨u, rfl⟩ := h
      exact Or.inl ⟨u, rfl, coeff_rename_mapDomain f hf P u, coeff_rename_mapDomain f hf _ u⟩
    · push Not at h
      exact Or.inr ⟨coeff_rename_eq_zero f P d (fun u hu => absurd hu (h u)),
        coeff_rename_eq_zero f _ d (fun u hu => absurd hu (h u))⟩
  refine ⟨?_, ?_⟩
  · ext d
    rw [w647814]
    rcases key d with ⟨u, -, h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, w647814]
    · rw [h1, h2, w328661]
  · intro hP d
    rcases key d with ⟨u, -, h1, -⟩ | ⟨h1, -⟩
    · rw [h1]; exact hP u
    · rw [h1]; exact V.zero_mem

theorem w736977.w755839 {S : w911996 w687479} {V} (h : w354130 S V) {Ω : Type} [Field Ω] [Algebra w687479 Ω] {W : ValuationSubring Ω}
    (hW : ∀ c ∈ V, algebraMap w687479 Ω c ∈ W) {w : S.ι → Ω} (hw : w736977 S V W w) : w360382 V W fun a => w (.inl a) := by
  intro P hP
  have he : aeval (fun a => w (.inl a)) P = aeval w (rename Sum.inl P) := by
    rw [aeval_rename]; rfl
  obtain ⟨hr, w573381⟩ := w261119 V Sum.inl Sum.inl_injective P
  refine ⟨?_, ?_⟩
  · rw [aeval_def, eval₂_eq]
    exact sum_mem fun d _ => mul_mem (hW _ (hP d)) (prod_mem fun i _ => pow_mem (hw.1 _) _)
  · rw [he, hw.2 _ (w573381 hP), hr]
    constructor
    · exact h.indep _
    · intro h0; rw [h0, map_zero]; exact (w945785 S V).zero_mem
end
end w955610

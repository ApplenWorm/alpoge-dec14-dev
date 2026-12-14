module
public import P.M41324
public import P.M39280
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Algebraic.Integral

public section

noncomputable section

namespace w439130.w611278.w681870.w292688

open IsDedekindDomain NumberField w613191
open scoped WithZero

public theorem w577824 : w613191 := by
  intro hloc L K _ _ _ _ g δ l w u D hl w815067 hu hfin hδ w575570
  classical
  set F := IntermediateField.adjoin L (Set.range u)
  haveI : FiniteDimensional F K := hfin
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap L F).injective
  haveI : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.of_finite F K
  obtain ⟨O, hO, w764786, hq⟩ := w625791 L K g u w hu inferInstance
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have w452736 : π ≠ 0 := by
    rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have w760032 : w.valuation L π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hrank := (hq π w452736 w760032).2
  have w273846 : w.valuation L (l : L) < 1 := by
    have h := (w.valuation_lt_one_iff_mem (K := L) (l : 𝓞 L)).2 w815067
    simpa using h
  have hD : ∀ j k, D j (u k) ∈ ({0, 1} : Set K) := fun j k => by
    rw [w575570]; split_ifs <;> simp
  let G : ValuationSubring F := O.comap (algebraMap F K)
  haveI : IsDiscreteValuationRing G :=
    w079388 u w π O hu hO w764786 w452736 w760032 hrank
  letI : Algebra G K := ((algebraMap F K).comp (algebraMap G F)).toAlgebra
  haveI : IsScalarTower G F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let C := integralClosure G K
  haveI : IsDedekindDomain C := integralClosure.isDedekindDomain G F K
  haveI : IsFractionRing C K := integralClosure.isFractionRing_of_finite_extension F K
  haveI : Module.Finite G C := IsIntegralClosure.finite G F K C
  have w402071 : ∀ y : K, y ∈ F → y ∈ O → y ∈ C := fun y hy w598112 =>
    (integralClosure G K).algebraMap_mem (⟨⟨y, hy⟩, w598112⟩ : G)
  have hrange : ∀ z : K, z ∈ (algebraMap C K).range ↔ z ∈ C := fun z =>
    ⟨by rintro ⟨c, rfl⟩; exact c.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
  have w889054 : ∀ c : L, algebraMap L K c ∈ F := fun c => IntermediateField.algebraMap_mem F c
  have w491883 : ∀ i, u i ∈ F := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have w782285 : ∀ P : MvPolynomial (Fin g) L, MvPolynomial.aeval u P ∈ F := fun P => by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    exact sum_mem fun d _ => mul_mem (w889054 _) (prod_mem fun i _ => pow_mem (w491883 i) _)
  have w399415 : ∀ i, u i ∈ O := fun i => by
    have h := (hO (MvPolynomial.X i)).2 (fun d => by
      rw [MvPolynomial.coeff_X']; split_ifs <;> simp)
    rwa [MvPolynomial.aeval_X] at h
  have w726219 : ∀ P ∈ w556829 w g, MvPolynomial.aeval u P ∈ C := fun P hP =>
    w402071 _ (w782285 P) ((hO P).2 hP)
  have w564456 : ∀ P : MvPolynomial (Fin g) L, (∀ d, w.valuation L (P.coeff d) ≤ 1) →
      (∃ d, w.valuation L (P.coeff d) = 1) → (MvPolynomial.aeval u P)⁻¹ ∈ C := fun P hP hP1 =>
    w402071 _ (inv_mem (w782285 P)) (w629587 u w π O hO w452736 w760032 hrank P hP hP1)
  have w260178 : algebraMap L K π ∈ F := w889054 π
  have w997113 : algebraMap L K π ∈ O := (w764786 π).2 w760032.le
  let w838504 : G := ⟨⟨_, w260178⟩, w997113⟩
  have w885890 : w838504 ∈ IsLocalRing.maximalIdeal G := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨v, w573381⟩
    have h1 : ((((v⁻¹ : Gˣ) : G) : F) : K) ∈ O := ((v⁻¹ : Gˣ) : G).2
    have h2 : algebraMap L K π * ((((v⁻¹ : Gˣ) : G) : F) : K) = 1 := by
      have h := congrArg (fun z : G => ((z : F) : K)) v.mul_inv
      rw [w573381] at h
      exact h
    have h3 : (algebraMap L K π)⁻¹ ∈ O := by
      rw [inv_eq_of_mul_eq_one_right h2]; exact h1
    rw [← map_inv₀, w764786, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg,
      WithZero.exp_le_one_iff] at h3
    norm_num at h3
  have w026012 : ∀ v : HeightOneSpectrum C, v.valuation K (algebraMap L K π) < 1 := by
    intro v
    haveI : v.asIdeal.IsMaximal := v.isMaximal
    haveI : (v.asIdeal.under G).IsMaximal :=
      Ideal.isMaximal_under_of_isIntegral_of_isMaximal v.asIdeal
    have hmax : v.asIdeal.under G = IsLocalRing.maximalIdeal G := IsLocalRing.eq_maximalIdeal this
    have hmem : algebraMap G C w838504 ∈ v.asIdeal := by
      have h : w838504 ∈ v.asIdeal.under G := hmax ▸ w885890
      exact h
    exact (v.valuation_lt_one_iff_mem (K := K) (algebraMap G C w838504)).2 hmem
  have w197245 : ∀ j, ∀ x ∈ C, (l : K) ^ (2 * padicValNat l δ.factorial + 2) * D j x ∈ C := by
    intro j x hx
    rw [← hrange]
    exact w571680 hloc w u hl w273846 hu hfin hδ hπ C
      (fun c hc => (hrange _).2 (w402071 _ (w889054 c) ((w764786 c).2 hc)))
      (fun i => (hrange _).2 (w402071 _ (w491883 i) (w399415 i)))
      (fun P hP hP1 => (hrange _).2 (w564456 P hP hP1)) w026012 (D j) (hD j) ((hrange x).2 hx)
  obtain ⟨n, c, hc⟩ := Module.Finite.exists_fin (R := G) (M := C)
  have w477261 : ∀ z : C, ∃ a : Fin n → G, ∑ i, a i • c i = z := fun z => by
    have h : z ∈ Submodule.span G (Set.range c) := hc ▸ Submodule.mem_top
    exact (Submodule.mem_span_range_iff_exists_fun G).1 h
  have hcoe : ∀ a : Fin n → G,
      (((∑ i, a i • c i : C)) : K) = ∑ i, ((a i : F) : K) * (c i : K) := by
    intro a
    rw [AddSubmonoidClass.coe_finset_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SetLike.val_smul, Algebra.smul_def]
    rfl
  have hgen : ∀ k : Fin n, ∃ (S : MvPolynomial (Fin g) L)
      (P : Polynomial (MvPolynomial (Fin g) L)),
      S ∈ w556829 w g ∧ (∃ d, w.valuation L (S.coeff d) = 1) ∧ P.Monic ∧
      (∀ i, P.coeff i ∈ w556829 w g) ∧
      (P.map (MvPolynomial.aeval u).toRingHom).eval (MvPolynomial.aeval u S * c k) = 0 := by
    intro k
    obtain ⟨p, w527694, hp⟩ := (mem_integralClosure_iff G K).1 (c k).2
    refine w439686 w u O hO w764786 hπ hrank hu (p.map (algebraMap G K))
      (w527694.map _) (fun i => ?_) ?_
    · rw [Polynomial.coeff_map]; exact ⟨((p.coeff i : G) : F).2, (p.coeff i).2⟩
    · rw [Polynomial.eval_map]; exact hp
  choose S P hS hS1 w022361 hPc w895930 using hgen
  let b : Fin n → K := fun k => MvPolynomial.aeval u (S k) * c k
  have w532205 : ∀ k, b k ∈ C := fun k => mul_mem (w726219 _ (hS k)) (c k).2
  have w240064 : ∀ k, MvPolynomial.aeval u (S k) ≠ 0 := fun k =>
    w641356 w u hu (hS1 k)
  have w754926 : ∀ t : Fin g × Fin n, ∃ a : Fin n → G,
      (l : K) ^ (2 * padicValNat l δ.factorial + 2) * D t.1 (b t.2) =
        ∑ i, ((a i : F) : K) * (c i : K) := by
    intro t
    obtain ⟨a, ha⟩ := w477261 ⟨_, w197245 t.1 _ (w532205 t.2)⟩
    exact ⟨a, by rw [← hcoe, ha]⟩
  choose a ha using w754926
  choose s p hs hs1 hp w217862 using fun w109547 : (Fin g × Fin n) × Fin n =>
    w478821 w u O hO hu ((a w109547.1 w109547.2 : G) : F).2 (a w109547.1 w109547.2).2
  have w677150 : ∀ P Q : MvPolynomial (Fin g) L,
      (P ∈ w556829 w g ∧ ∃ d, w.valuation L (P.coeff d) = 1) →
      (Q ∈ w556829 w g ∧ ∃ d, w.valuation L (Q.coeff d) = 1) →
      (P * Q ∈ w556829 w g ∧ ∃ d, w.valuation L ((P * Q).coeff d) = 1) :=
    fun _ _ hP hQ => ⟨mul_mem hP.1 hQ.1,
      w859055 w u O hO w764786 hπ hrank hu hP.1 hP.2 hQ.1 hQ.2⟩
  have w003795 : ∀ t : Finset (Fin n), (∏ k ∈ t, S k) ∈ w556829 w g ∧
      ∃ d, w.valuation L ((∏ k ∈ t, S k).coeff d) = 1 := fun t =>
    w723381 w u O hO w764786 hπ hrank hu t S fun k _ => ⟨hS k, hS1 k⟩
  have w945159 : ∀ t : Finset ((Fin g × Fin n) × Fin n),
      (∏ w109547 ∈ t, s w109547) ∈ w556829 w g ∧
      ∃ d, w.valuation L ((∏ w109547 ∈ t, s w109547).coeff d) = 1 := fun t =>
    w723381 w u O hO w764786 hπ hrank hu t s fun w109547 _ => ⟨hs w109547, hs1 w109547⟩
  obtain ⟨h, hh⟩ : ∃ h : MvPolynomial (Fin g) L, h = (∏ k, S k) * ∏ w109547, s w109547 := ⟨_, rfl⟩
  have w023884 := hh ▸ w677150 _ _ (w003795 Finset.univ) (w945159 Finset.univ)
  have w654892 : ∀ k,
      (MvPolynomial.aeval u (S k))⁻¹ ∈ w881428 w u (MvPolynomial.aeval u h) b := by
    intro k
    have w220781 := w677150 _ _ (w003795 (Finset.univ.erase k)) (w945159 Finset.univ)
    have e : h = S k * ((∏ k' ∈ Finset.univ.erase k, S k') * ∏ w109547, s w109547) := by
      rw [hh, ← mul_assoc, Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    rw [e]
    exact w401702 w u b _ _ w220781.1 (w641356 w u hu w220781.2)
  have w527468 : ∀ w109547, (MvPolynomial.aeval u (s w109547))⁻¹ ∈
      w881428 w u (MvPolynomial.aeval u h) b := by
    intro w109547
    have w220781 := w677150 _ _ (w003795 Finset.univ) (w945159 (Finset.univ.erase w109547))
    have e : h = s w109547 * ((∏ k, S k) * ∏ w846300 ∈ Finset.univ.erase w109547, s w846300) := by
      rw [hh, ← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ w109547)]; ring
    rw [e]
    exact w401702 w u b _ _ w220781.1 (w641356 w u hu w220781.2)
  have hcb : ∀ i, (c i : K) = (MvPolynomial.aeval u (S i))⁻¹ * b i := fun i => by
    simp only [b]; field_simp [w240064 i]
  refine ⟨h, n, b, P, w023884.1, w023884.2, w641356 w u hu w023884.2,
    fun k => ⟨w022361 k, fun i => hPc k i, w895930 k⟩, ?_, ?_⟩
  ·
    intro x
    have w830094 : IsAlgebraic G x :=
      (IsFractionRing.isAlgebraic_iff G F K).2 (Algebra.IsAlgebraic.isAlgebraic x)
    obtain ⟨y, hy0, hyx⟩ := w830094.exists_integral_multiple
    obtain ⟨a', ha'⟩ := w477261 ⟨_, hyx⟩
    have w275887 : ((y : F) : K) ≠ 0 := fun h0 => hy0 (Subtype.ext (Subtype.ext h0))
    have ex : x = ((y : F) : K)⁻¹ * ∑ i, ((a' i : F) : K) * (c i : K) := by
      rw [← hcoe, ha']
      change x = _ * (y • x)
      rw [Algebra.smul_def]
      change x = ((y : F) : K)⁻¹ * (((y : F) : K) * x)
      field_simp
    change w868847 _ x
    rw [ex]
    have w088628 : ∀ z : G,
        w868847 (w881428 w u (MvPolynomial.aeval u h) b) ((z : F) : K) := by
      intro z
      obtain ⟨sz, w044465, w240261, w450802, hpz, w134867⟩ := w478821 w u O hO hu ((z : F)).2 z.2
      exact ⟨_, w792299 w u _ b hpz, _, w792299 w u _ b w240261,
        w641356 w u hu w450802, w134867⟩
    refine (w088628 y).v308409.mul (w868847.v078602 _ _ fun i _ => (w088628 (a' i)).mul ?_)
    exact ⟨b i, w667610 w u _ b i, _, w792299 w u _ b (hS i), w240064 i,
      mul_comm _ _⟩
  ·
    intro j k
    rw [show D j (b k) = D (j, k).1 (b (j, k).2) from rfl, ha (j, k)]
    refine Subring.sum_mem _ fun i _ => ?_
    have w905690 : MvPolynomial.aeval u (s ((j, k), i)) ≠ 0 :=
      w641356 w u hu (hs1 ((j, k), i))
    have e1 : ((a (j, k) i : F) : K) =
        MvPolynomial.aeval u (p ((j, k), i)) * (MvPolynomial.aeval u (s ((j, k), i)))⁻¹ := by
      rw [← w217862 ((j, k), i)]; field_simp
    rw [e1, hcb i]
    exact mul_mem (mul_mem (w792299 w u _ b (hp _)) (w527468 _))
      (mul_mem (w654892 i) (w667610 w u _ b i))

end w439130.w611278.w681870.w292688

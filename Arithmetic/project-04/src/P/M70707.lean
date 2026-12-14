import Mathlib
import P.M33801

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610
open MvPolynomial E291425
noncomputable section

abbrev w771037 (V : ValuationSubring w687479) : Type := IsLocalRing.ResidueField V

open Classical in
def w657514 (V : ValuationSubring w687479) (a : w687479) : w771037 V :=
  if h : a ∈ V then IsLocalRing.residue V ⟨a, h⟩ else 0

def w296764 {ι : Type} (V : ValuationSubring w687479) (P : MvPolynomial ι w687479) : MvPolynomial ι (w771037 V) :=
  ∑ m ∈ P.support, monomial m (w657514 V (P.coeff m))

def w945785 (S : w911996 w687479) (V : ValuationSubring w687479) : Ideal (MvPolynomial S.ι (w771037 V)) :=
  Ideal.span (w296764 V '' {P | P ∈ S.I ∧ ∀ m, P.coeff m ∈ V})

def w840385 (S : w911996 w687479) (V : ValuationSubring w687479) (i : S.ι) : MvPolynomial S.ι (w771037 V) := w296764 V (S.F i)

structure w354130 (S : w911996 w687479) (V : ValuationSubring w687479) : Prop where
  coef : ∀ i m, (S.F i).coeff m ∈ V
  prime : (w945785 S V).IsPrime
  normal : IsIntegrallyClosed (MvPolynomial S.ι (w771037 V) ⧸ w945785 S V)
  indep : ∀ P : MvPolynomial (Fin S.n) (w771037 V), rename Sum.inl P ∈ w945785 S V → P = 0
  integral : ∀ j, ∃ χ : Polynomial (MvPolynomial (Fin S.n) (w771037 V)), χ.Monic ∧
    χ.eval₂ (rename Sum.inl : _ →ₐ[w771037 V] MvPolynomial S.ι (w771037 V)).toRingHom (X (Sum.inr j)) ∈ w945785 S V
  maps : ∀ P ∈ w945785 S V, bind₁ (w840385 S V) P ∈ w945785 S V
  pole : ∀ (Ω : Type) [Field Ω] [Algebra (w771037 V) Ω] (y : S.ι → Ω) (O : ValuationSubring Ω), Over (w771037 V) O →
    w945785 S V ≤ w001567 (w771037 V) y →
    max 1 (w874281 O fun i => aeval y (w840385 S V (.inl i))) = max 1 (w874281 O fun i => y (.inl i)) ^ S.d

def w998770 (S : w911996 w687479) (V : ValuationSubring w687479) (h : w354130 S V) : w593071 (w771037 V) where
  n := S.n
  M := S.M
  d := S.d
  two_le := S.two_le
  I := w945785 S V
  prime := h.prime
  normal := h.normal
  indep := h.indep
  integral := h.integral
  F := w840385 S V
  maps := h.maps
  pole := h.pole

theorem w695602 (V : ValuationSubring w687479) : IsAlgClosed (w771037 V) := by
  open Polynomial in
  refine IsAlgClosed.of_exists_root _ (fun p w527694 hirr => ?_)
  obtain ⟨q, w157193, w577688, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (Polynomial.map_surjective (IsLocalRing.residue V) IsLocalRing.residue_surjective p) w527694
  have w795580 : (q.map (algebraMap V w687479)).degree ≠ 0 := by
    rw [hqm.degree_map, w577688]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root _ w795580
  have hint : IsIntegral V a := ⟨q, hqm, by rw [← Polynomial.eval_map]; exact ha⟩
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := w687479)).1 hint
  have hy : q.eval y = 0 := by
    have h0 : algebraMap V w687479 (q.eval y) = 0 := by
      rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
      exact ha
    exact (map_eq_zero_iff _ (IsFractionRing.injective V w687479)).1 h0
  refine ⟨IsLocalRing.residue V y, ?_⟩
  rw [← w157193, Polynomial.eval_map, Polynomial.eval₂_at_apply, hy, map_zero]

theorem w692747 (Ω : Type) [Field Ω] [Algebra w687479 Ω] (O : ValuationSubring Ω) (p : ℕ)
    (h : O.valuation (p : Ω) < 1) : (O.comap (algebraMap w687479 Ω)).valuation (p : w687479) < 1 := by
  by_contra hc
  rw [not_lt] at hc
  have hmem : ((p : w687479)) ∈ O.comap (algebraMap w687479 Ω) := by
    rw [ValuationSubring.mem_comap, map_natCast]
    exact natCast_mem O p
  have h1 : (O.comap (algebraMap w687479 Ω)).valuation (p : w687479) = 1 :=
    le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 hmem) hc
  have hinv : ((p : w687479))⁻¹ ∈ O.comap (algebraMap w687479 Ω) := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, h1, inv_one]
  rw [ValuationSubring.mem_comap, map_inv₀, map_natCast, ← ValuationSubring.valuation_le_one_iff,
    map_inv₀] at hinv
  have hp0 : O.valuation (p : Ω) ≠ 0 := by
    intro h0
    rw [h0, inv_zero] at hinv
    have : (p : w687479) = 0 := by
      rw [← map_eq_zero_iff _ (algebraMap w687479 Ω).injective, map_natCast]
      exact (Valuation.zero_iff _).1 h0
    rw [this, map_zero] at h1
    exact zero_ne_one h1
  have := (inv_le_one₀ (pos_iff_ne_zero.2 hp0)).1 hinv
  exact absurd h (not_lt.2 this)

theorem w389498 (V : ValuationSubring w687479) (a : V) : w657514 V (a : w687479) = IsLocalRing.residue V a := by
  simp [w657514, a.2]

theorem w178208 {ι : Type} (V : ValuationSubring w687479) (P : MvPolynomial ι w687479)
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
    rw [← w389498 V ⟨P.coeff m, hP m⟩]

theorem w607456 {ι : Type} (V : ValuationSubring w687479) (P : MvPolynomial ι w687479)
    (hP : ∀ m, P.coeff m ∈ V) (w : ι → w687479) (hw : ∀ i, w i ∈ V) :
    aeval (fun i => w657514 V (w i)) (w296764 V P) = w657514 V (aeval w P) := by
  obtain ⟨Q, h1, h2⟩ := w178208 V P hP
  set w' : ι → V := fun i => ⟨w i, hw i⟩
  have hw1 : (fun i => w657514 V (w i)) = fun i => IsLocalRing.residue V (w' i) := by
    funext i; exact w389498 V (w' i)
  have w503105 : w = fun i => V.subtype (w' i) := by funext i; rfl
  rw [← h2, ← h1, hw1, w503105, aeval_def, eval₂_map, aeval_def, eval₂_map]
  have e1 : eval₂ ((algebraMap (w771037 V) (w771037 V)).comp (IsLocalRing.residue V))
      (fun i => IsLocalRing.residue V (w' i)) Q = IsLocalRing.residue V (eval w' Q) := by
    rw [eval_eq, eval₂_eq, map_sum]
    simp [map_prod, map_pow]
  have e2 : eval₂ ((algebraMap w687479 w687479).comp V.subtype) (fun i => V.subtype (w' i)) Q =
      ((eval w' Q : V) : w687479) := by
    rw [eval_eq, eval₂_eq]
    simp
  rw [e1, e2, w389498]

theorem w285830 (S : w911996 w687479) (V : ValuationSubring w687479) (h : w354130 S V) (w : S.ι → w687479) (hw : ∀ i, w i ∈ V) :
    (w998770 S V h).v987712 (fun i => w657514 V (w i)) = fun i => w657514 V (S.v987712 w i) := by
  funext j
  show aeval (fun i => w657514 V (w i)) (w840385 S V j) = w657514 V (aeval w (S.F j))
  exact w607456 V (S.F j) (h.coef j) w hw

theorem w665731 (S : w911996 w687479) (V : ValuationSubring w687479) (h : w354130 S V) (w : S.ι → w687479)
    (hw : ∀ i, w i ∈ V) (i : S.ι) : S.v987712 w i ∈ V := by
  show aeval w (S.F i) ∈ V
  rw [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine V.toSubring.sum_mem fun m _ => V.toSubring.mul_mem ?_ ?_
  · simpa using h.coef i m
  · exact V.toSubring.prod_mem fun j _ => V.toSubring.pow_mem (hw j) _

theorem w777000 (S : w911996 w687479) (V : ValuationSubring w687479) (h : w354130 S V) (x : S.ι → w687479) (hx : ∀ i, x i ∈ V) :
    ∀ n i, S.v987712^[n] x i ∈ V := by
  intro n
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply']
    exact w665731 S V h _ ih i

theorem w942535 (K : IntermediateField ℚ w687479) (hK : FiniteDimensional ℚ K)
    (V : ValuationSubring w687479) (p : ℕ) (hp : p.Prime) (hV : V.valuation (p : w687479) < 1) :
    {r : w771037 V | ∃ a : V, (a : w687479) ∈ K ∧ IsLocalRing.residue V a = r}.Finite := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hpk : ((p : ℕ) : w771037 V) = 0 := by
    have hm : (p : V) ∈ IsLocalRing.maximalIdeal V := by
      rw [ValuationSubring.valuation_lt_one_iff]; simpa using hV
    rw [← map_natCast (IsLocalRing.residue V)]
    exact (IsLocalRing.residue_eq_zero_iff _).2 hm
  have : CharP (w771037 V) p := (CharP.charP_iff_prime_eq_zero hp).2 hpk
  let _ : Algebra (ZMod p) (w771037 V) := ZMod.algebra (w771037 V) p
  set S0 := {r : w771037 V | ∃ a : V, (a : w687479) ∈ K ∧ IsLocalRing.residue V a = r} with hS0
  have key : ∀ t : Finset (w771037 V), (LinearIndependent (ZMod p) fun i : t => (i : w771037 V)) →
      (t : Set (w771037 V)) ⊆ S0 → t.card ≤ Module.finrank ℚ K := by
    intro t ht w082701
    have hlift : ∀ i : t, ∃ a : V, (a : w687479) ∈ K ∧ IsLocalRing.residue V a = i := fun i => w082701 i.2
    choose a haK w870350 using hlift
    let f : t → K := fun i => ⟨a i, haK i⟩
    have w085801 : LinearIndependent ℤ f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      by_contra w713276
      push Not at w713276
      obtain ⟨i0, w802658⟩ := w713276
      obtain ⟨h, hgh, hgcd⟩ := Finset.extract_gcd g (Finset.univ_nonempty_iff.2 ⟨i0⟩)
      have hd : Finset.univ.gcd g ≠ 0 := by
        intro w579870; apply w802658; rw [Finset.gcd_eq_zero_iff] at w579870; exact w579870 i0 (Finset.mem_univ _)
      have hh : ∑ i, h i • f i = 0 := by
        have h2 : (Finset.univ.gcd g) • ∑ i, h i • f i = 0 := by
          rw [Finset.smul_sum, ← hg]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [hgh i (Finset.mem_univ _), mul_smul]
        exact (smul_eq_zero.1 h2).resolve_left hd
      have hV0 : ∑ i, (h i : V) * a i = 0 := by
        apply Subtype.ext
        have h3 := congrArg (fun z : K => (z : w687479)) hh
        simpa [f, zsmul_eq_mul] using h3
      have hk : ∑ i, ((h i : ZMod p)) • (i : w771037 V) = 0 := by
        have h4 := congrArg (IsLocalRing.residue V) hV0
        rw [map_sum, map_zero] at h4
        rw [← h4]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, map_intCast, w870350 i, Algebra.smul_def, map_intCast]
      have w264725 : ∀ i, (p : ℤ) ∣ h i := fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ((Fintype.linearIndependent_iff.1 ht) (fun i => (h i : ZMod p)) hk i)
      have h5 : (p : ℤ) ∣ Finset.univ.gcd h := Finset.dvd_gcd fun i _ => w264725 i
      rw [hgcd] at h5
      have w911673 : (p : ℤ) = 1 := Int.eq_one_of_dvd_one (Int.natCast_nonneg p) h5
      exact hp.ne_one (by exact_mod_cast w911673)
    have w606310 : LinearIndependent ℚ f := (LinearIndependent.iff_fractionRing ℤ ℚ).1 w085801
    have h7 := w606310.fintype_card_le_finrank
    simpa using h7
  obtain ⟨b, w418262, w847326, w148642⟩ := exists_linearIndependent (ZMod p) S0
  have w213324 : b.Finite := by
    by_contra hinf
    obtain ⟨t, w802162, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank ℚ K + 1)
    have w836445 : LinearIndependent (ZMod p) fun i : t => (i : w771037 V) := w148642.comp (fun i : t => (⟨i.1, w802162 i.2⟩ : b)) (fun i j hij => by simp only [Subtype.mk.injEq] at hij; exact Subtype.ext hij)
    have := key t w836445 (w802162.trans w418262)
    omega
  have : FiniteDimensional (ZMod p) (Submodule.span (ZMod p) S0) := by
    rw [← w847326]; exact FiniteDimensional.span_of_finite (ZMod p) w213324
  have : Finite (Submodule.span (ZMod p) S0) := Module.finite_of_finite (ZMod p)
  exact (Set.toFinite ((Submodule.span (ZMod p) S0 : Set (w771037 V)))).subset Submodule.subset_span

theorem w241086 (S : w911996 w687479) (x : S.ι → w687479) (V : ValuationSubring w687479) (p : ℕ) (hp : p.Prime)
    (hV : V.valuation (p : w687479) < 1) : {u : S.ι → w771037 V | ∃ n, u = fun i => w657514 V (S.v987712^[n] x i)}.Finite := by
  classical
  set G : Set w687479 := Set.range x ∪ ⋃ i, (fun m => (S.F i).coeff m) '' ((S.F i).support : Set _) with hG
  have hGf : G.Finite :=
    (Set.finite_range x).union (Set.finite_iUnion fun i => (Finset.finite_toSet _).image _)
  have : Finite G := hGf.to_subtype
  have hK : FiniteDimensional ℚ (IntermediateField.adjoin ℚ G) :=
    IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  have w639332 : ∀ i m, (S.F i).coeff m ∈ IntermediateField.adjoin ℚ G := by
    intro i m
    by_cases hm : m ∈ (S.F i).support
    · exact IntermediateField.subset_adjoin _ _ (Or.inr (Set.mem_iUnion.2 ⟨i, m, hm, rfl⟩))
    · rw [MvPolynomial.notMem_support_iff.1 hm]; exact zero_mem _
  have w168412 : ∀ n i, S.v987712^[n] x i ∈ IntermediateField.adjoin ℚ G := by
    intro n
    induction n with
    | zero => intro i; exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)
    | succ n ih =>
      intro i
      rw [Function.iterate_succ_apply']
      simp only [w593071.v987712]
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
      exact sum_mem fun m _ => mul_mem (by simpa using w639332 i m) (prod_mem fun j _ => pow_mem (ih j) _)
  have hT := (w942535 (IntermediateField.adjoin ℚ G) hK V p hp hV).insert 0
  refine (Set.Finite.pi (t := fun _ : S.ι => insert (0 : w771037 V)
    {r : w771037 V | ∃ a : V, (a : w687479) ∈ IntermediateField.adjoin ℚ G ∧ IsLocalRing.residue V a = r})
    fun _ => hT).subset ?_
  rintro u ⟨n, rfl⟩
  rw [Set.mem_univ_pi]
  intro i
  simp only [w657514]
  split_ifs with h
  · exact Or.inr ⟨⟨_, h⟩, w168412 n i, rfl⟩
  · exact Or.inl rfl

theorem w622355 (Ω : Type) [Field Ω] [Algebra w687479 Ω] (O : ValuationSubring Ω) (a c : w687479)
    (ha : a ∈ O.comap (algebraMap w687479 Ω)) (hc : c ∈ O.comap (algebraMap w687479 Ω))
    (h : O.valuation (algebraMap w687479 Ω a - algebraMap w687479 Ω c) < 1) :
    w657514 (O.comap (algebraMap w687479 Ω)) a = w657514 (O.comap (algebraMap w687479 Ω)) c := by
  unfold w657514
  simp only [ha, hc, ↓reduceDIte]
  apply (Ideal.Quotient.eq).2
  by_contra hn
  have hu : IsUnit ((⟨a, ha⟩ : O.comap (algebraMap w687479 Ω)) - ⟨c, hc⟩) := by
    rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hn
  obtain ⟨u, hu⟩ := hu
  have w107972 : ((u : O.comap (algebraMap w687479 Ω)) : w687479) = a - c := by rw [hu]; rfl
  have hinv : ((u : O.comap (algebraMap w687479 Ω)) : w687479) * (((u⁻¹ : (O.comap (algebraMap w687479 Ω))ˣ) :
      O.comap (algebraMap w687479 Ω)) : w687479) = 1 := by
    have := congrArg Subtype.val u.mul_inv
    exact this
  have hmem : algebraMap w687479 Ω (((u⁻¹ : (O.comap (algebraMap w687479 Ω))ˣ) : O.comap (algebraMap w687479 Ω)) : w687479) ∈ O :=
    ValuationSubring.mem_comap.1 (((u⁻¹ : (O.comap (algebraMap w687479 Ω))ˣ) : O.comap (algebraMap w687479 Ω)).2)
  have hle := (ValuationSubring.valuation_le_one_iff O _).2 hmem
  have h1 := congrArg (fun z => O.valuation (algebraMap w687479 Ω z)) hinv
  simp only [map_mul, map_one, w107972, map_sub] at h1
  have : O.valuation (algebraMap w687479 Ω a - algebraMap w687479 Ω c) *
      O.valuation (algebraMap w687479 Ω (((u⁻¹ : (O.comap (algebraMap w687479 Ω))ˣ) : O.comap (algebraMap w687479 Ω)) : w687479))
      < 1 :=
    lt_of_le_of_lt (by
      calc _ ≤ O.valuation (algebraMap w687479 Ω a - algebraMap w687479 Ω c) * 1 := by gcongr
        _ = _ := mul_one _) h
  rw [h1] at this
  exact lt_irrefl _ this

theorem w501469 (ι : Type) (Ω : Type) [Field Ω] [Algebra w687479 Ω] (O : ValuationSubring Ω)
    (P : MvPolynomial ι w687479) (hP : ∀ m, P.coeff m ∈ O.comap (algebraMap w687479 Ω)) (u v : ι → Ω)
    (hu : ∀ i, u i ∈ O) (w573381 : ∀ i, v i ∈ O) (huv : ∀ i, O.valuation (u i - v i) < 1) :
    O.valuation (aeval u P - aeval v P) < 1 := by
  obtain ⟨Q, rfl⟩ : P ∈ Set.range (MvPolynomial.map (O.comap (algebraMap w687479 Ω)).subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨m, _, rfl⟩ := mem_coeffs_iff.1 hx
    exact ⟨⟨_, hP m⟩, rfl⟩
  let g : O.comap (algebraMap w687479 Ω) →+* O :=
    ((algebraMap w687479 Ω).comp (O.comap (algebraMap w687479 Ω)).subtype).codRestrict O (fun x => x.2)
  have key : ∀ (w : ι → Ω) (w' : ι → O), (∀ i, (w' i : Ω) = w i) →
      aeval w (MvPolynomial.map (O.comap (algebraMap w687479 Ω)).subtype Q) = ((eval₂ g w' Q : O) : Ω) := by
    intro w w' hw
    have e1 : ((eval₂ g w' Q : O) : Ω) = eval₂ (O.subtype.comp g) (O.subtype ∘ w') Q :=
      eval₂_comp_left O.subtype g w' Q
    rw [e1, aeval_def, eval₂_map]
    congr 1
    funext i
    exact (hw i).symm
  rw [key u (fun i => ⟨u i, hu i⟩) (fun _ => rfl), key v (fun i => ⟨v i, w573381 i⟩) (fun _ => rfl)]
  show O.valuation ((eval₂ g (fun i => ⟨u i, hu i⟩) Q - eval₂ g (fun i => ⟨v i, w573381 i⟩) Q : O) : Ω) < 1
  rw [← ValuationSubring.valuation_lt_one_iff, ← Ideal.Quotient.eq, eval₂_comp_left, eval₂_comp_left]
  congr 1
  funext i
  exact Ideal.Quotient.eq.2 ((ValuationSubring.valuation_lt_one_iff O _).2 (huv i))

theorem w545711 (S : w911996 w687479) (Ω : Type) [Field Ω] [Algebra w687479 Ω] (O : ValuationSubring Ω)
    (h : w354130 S (O.comap (algebraMap w687479 Ω))) (y : ℤ → S.ι → Ω) (w : ℤ → S.ι → w687479)
    (hy : ∀ b, S.v987712 (y (b + 1)) = y b)
    (hw : ∀ b i, w b i ∈ O.comap (algebraMap w687479 Ω) ∧ O.valuation (y b i - algebraMap w687479 Ω (w b i)) < 1) (b : ℤ) :
    (fun i => w657514 (O.comap (algebraMap w687479 Ω)) (S.v987712 (w (b + 1)) i)) =
      fun i => w657514 (O.comap (algebraMap w687479 Ω)) (w b i) := by
  funext i
  have w598112 : ∀ c j, y c j ∈ O := fun c j => by
    have h1 := (hw c j).2
    have h2 := ValuationSubring.mem_comap.1 (hw c j).1
    have e : y c j = (y c j - algebraMap w687479 Ω (w c j)) + algebraMap w687479 Ω (w c j) := by ring
    rw [e]
    exact O.add_mem _ _ ((ValuationSubring.valuation_le_one_iff O _).1 (le_of_lt h1)) h2
  have happ : ∀ c j, S.v987712 (w c) j = aeval (w c) (S.F j) := fun _ _ => rfl
  apply w622355 Ω O
  · rw [happ]
    show eval (w (b + 1)) (S.F i) ∈ _
    exact eval_mem (fun m _ => h.coef i m) (fun j => (hw (b + 1) j).1)
  · exact (hw b i).1
  · have e1 : algebraMap w687479 Ω (S.v987712 (w (b + 1)) i) =
        aeval (fun j => algebraMap w687479 Ω (w (b + 1) j)) (S.F i) := by
      rw [happ]
      exact (aeval_algebraMap_apply Ω (w (b + 1)) (S.F i)).symm
    have e2 : y b i = aeval (y (b + 1)) (S.F i) := by rw [← hy b]; rfl
    have w694113 : algebraMap w687479 Ω (S.v987712 (w (b + 1)) i) - algebraMap w687479 Ω (w b i) =
        (aeval (fun j => algebraMap w687479 Ω (w (b + 1) j)) (S.F i) - aeval (y (b + 1)) (S.F i)) +
          (y b i - algebraMap w687479 Ω (w b i)) := by
      rw [e1, ← e2]; ring
    rw [w694113]
    apply Valuation.map_add_lt _ _ (hw b i).2
    apply w501469 _ Ω O (S.F i) (fun m => h.coef i m)
    · exact fun j => ValuationSubring.mem_comap.1 (hw (b + 1) j).1
    · exact w598112 (b + 1)
    · intro j
      rw [Valuation.map_sub_swap]
      exact (hw (b + 1) j).2

theorem w612679 {α : Type} (f : α → α) (z : ℤ → α) (h : ∀ b, f (z (b + 1)) = z b)
    (b : ℤ) (k : ℕ) : f^[k] (z (b + k)) = z b := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, show b + ((k + 1 : ℕ) : ℤ) = (b + k) + 1 by push_cast; ring, h, ih]

theorem w112986 {α : Type} (f : α → α) (z : ℤ → α) (T : Set α) (hT : T.Finite) (hz : ∀ b, z b ∈ T)
    (h : ∀ b, f (z (b + 1)) = z b) : ∃ π : ℕ, 0 < π ∧ ∀ b, z (b + π) = z b := by
  classical
  set n := hT.toFinset.card with hn
  refine ⟨n.factorial, Nat.factorial_pos _, fun b => ?_⟩
  have key : ∀ i j : ℕ, i < j → j ≤ n →
      z (b + n.factorial + i) = z (b + n.factorial + j) → z (b + n.factorial) = z b := by
    intro i j hij hjn he
    set y := z (b + n.factorial + i) with hy
    have hp : f^[j - i] y = y := by
      have h1 := w612679 f z h (b + n.factorial + i) (j - i)
      rw [show b + (n.factorial : ℤ) + i + ((j - i : ℕ) : ℤ) = b + n.factorial + j by
        push_cast [hij.le]; ring, ← he] at h1
      exact h1
    have hper : Function.IsPeriodicPt f (j - i) y := hp
    have hdvd : j - i ∣ n.factorial := Nat.dvd_factorial (by omega) (by omega)
    obtain ⟨m, hm⟩ := hdvd
    have hfix : f^[n.factorial] y = y := by
      rw [hm]; exact (hper.mul_const m).eq
    have e1 := w612679 f z h (b + n.factorial) i
    have e2 := w612679 f z h b (i + n.factorial)
    rw [show b + ((i + n.factorial : ℕ) : ℤ) = b + n.factorial + i by push_cast; ring,
      Function.iterate_add_apply, ← hy, hfix] at e2
    rw [← e1, ← e2]
  have hmaps : ∀ j ∈ Finset.range (n + 1), z (b + n.factorial + j) ∈ hT.toFinset :=
    fun j _ => by simpa using hz _
  obtain ⟨i, hi, j, hj, hij, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp [hn]) hmaps
  simp only [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt (by omega) heq
  · exact key j i hlt (by omega) heq.symm

end
end w955610

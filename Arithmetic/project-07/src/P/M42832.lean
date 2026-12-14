module
public import P.M15303

@[expose] public section

noncomputable section
namespace w387988.w530595
open Polynomial IntermediateField w387988.w897473

namespace w093950

theorem w906233 {K : Type} [Field K] [Algebra ℚ K] (x y : K) (p : ℚ[X][X]) :
    aevalAeval x y p = eval₂ (aeval x).toRingHom y p := by
  have h : ((aevalAeval x y : ℚ[X][X] →ₐ[ℚ] K) : ℚ[X][X] →+* K) = eval₂RingHom (aeval x).toRingHom y :=
    Polynomial.ringHom_ext (fun a => by simp) (by simp)
  exact DFunLike.congr_fun h p

theorem w332404 {K : Type} [Field K] [Algebra ℚ K] {P Q : ℚ[X][X]} {x y : K}
    (hP : P.Monic) (hm : w887255 P x y) (hQ : aevalAeval x y Q = 0) : Q %ₘ P = 0 := by
  have w432456 : aevalAeval x y P = 0 := by rw [w906233]; exact hm.root
  have hR : aevalAeval x y (Q %ₘ P) = 0 := by
    have h := congrArg (aevalAeval x y) (modByMonic_add_div Q P)
    rw [map_add, map_mul, w432456, zero_mul, add_zero, hQ] at h
    exact h
  have hP1 : P ≠ 1 := fun h => by simpa [h] using hm.natDegree_pos
  have hlt := natDegree_modByMonic_lt Q hP hP1
  by_contra w713276
  let φ : ℚ[X] →+* ℚ⟮x⟯ := eval₂RingHom (algebraMap ℚ ℚ⟮x⟯) (AdjoinSimple.gen ℚ x)
  have w827762 : ∀ p, algebraMap ℚ⟮x⟯ K (φ p) = aeval x p := fun p => by
    rw [coe_eval₂RingHom, hom_eval₂, AdjoinSimple.algebraMap_gen, aeval_def,
      RingHom.ext_rat ((algebraMap ℚ⟮x⟯ K).comp (algebraMap ℚ ℚ⟮x⟯)) (algebraMap ℚ K)]
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra h0
    exact hm.transcendental ⟨p, h0, by rw [← w827762, hp, map_zero]⟩
  have hfin : FiniteDimensional ℚ⟮x⟯ K :=
    Module.finite_of_finrank_pos (hm.natDegree_eq ▸ hm.natDegree_pos)
  have hy : aeval y ((Q %ₘ P).map φ) = 0 := by
    rw [aeval_def, eval₂_map, show (algebraMap ℚ⟮x⟯ K).comp φ = (aeval x).toRingHom from RingHom.ext w827762,
      ← w906233, hR]
  have hne' : (Q %ₘ P).map φ ≠ 0 := (Polynomial.map_ne_zero_iff hφ).2 w713276
  have w795580 := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ⟮x⟯ y hne' hy)
  have htop : ℚ⟮x⟯⟮y⟯ = ⊤ := by
    have hq : ∀ q : ℚ, algebraMap ℚ K q ∈ (ℚ⟮x⟯⟮y⟯).toSubfield := fun q =>
      IntermediateField.algebraMap_mem ℚ⟮x⟯⟮y⟯ (⟨algebraMap ℚ K q, IntermediateField.algebraMap_mem ℚ⟮x⟯ q⟩ : ℚ⟮x⟯)
    have hle : ℚ⟮x, y⟯ ≤ (ℚ⟮x⟯⟮y⟯).toSubfield.toIntermediateField hq := by
      have hx : x ∈ ℚ⟮x⟯⟮y⟯ := by
        rw [← AdjoinSimple.algebraMap_gen ℚ x]
        exact IntermediateField.algebraMap_mem ℚ⟮x⟯⟮y⟯ _
      have hy' : y ∈ ℚ⟮x⟯⟮y⟯ := mem_adjoin_simple_self _ _
      exact adjoin_le_iff.2 (Set.insert_subset_iff.2 ⟨hx, Set.singleton_subset_iff.2 hy'⟩)
    rw [hm.adjoin_eq] at hle
    exact eq_top_iff.2 fun z _ => hle (mem_top (x := z))
  have hfr : Module.finrank ℚ⟮x⟯ K = (minpoly ℚ⟮x⟯ y).natDegree := by
    rw [← adjoin.finrank (IsIntegral.of_finite ℚ⟮x⟯ y), htop, finrank_top']
  have h2 : ((Q %ₘ P).map φ).natDegree ≤ (Q %ₘ P).natDegree := natDegree_map_le
  have h3 := hm.natDegree_eq
  omega

theorem w624136 {K : Type} [Field K] [Algebra ℚ K] {ι : K →ₐ[ℚ] LaurentSeries ℚ} {x y f : K} {x₀ y₀ : ℚ}
    (hb : w863326 ι x y x₀ y₀) (hf : w240716 ι 3 f) (O : ValuationSubring K)
    (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) :
    (x - algebraMap ℚ K x₀) ^ 3 * f ∈ O ∨ (x ∉ O ∧ (x - algebraMap ℚ K x₀) ^ 3 * f / x ^ 3 ∈ O) := by
  rcases hf.2 O hO with w439759 | w225198
  · by_cases hx : x ∈ O
    · exact Or.inl (mul_mem (pow_mem (sub_mem hx (hO x₀)) 3) w439759)
    · refine Or.inr ⟨hx, ?_⟩
      have hx0 : x ≠ 0 := fun h => hx (h ▸ O.zero_mem)
      have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
      have h : (x - algebraMap ℚ K x₀) ^ 3 * f / x ^ 3 = (1 - algebraMap ℚ K x₀ * x⁻¹) ^ 3 * f := by
        field_simp
      rw [h]
      exact mul_mem (pow_mem (sub_mem (one_mem O) (mul_mem (hO x₀) hinv)) 3) w439759
  · left
    rw [w225198, map_mul, map_pow, hb.1, HahnSeries.single_pow]
    by_cases h0 : ι f = 0
    · simp [h0]
    · have h1 := hf.1
      rw [HahnSeries.order_mul (by simp) h0, HahnSeries.order_single (by simp)]
      simp only [nsmul_eq_mul, mul_one, Nat.cast_ofNat] at h1 ⊢
      omega

theorem w927491 {d M N : ℕ} {A : ℚ[X][X]} {B B' : ℚ[X]} {x₀ : ℚ}
    (hA : w868847 (fun _ => True) d M A B) (hB' : B' ≠ 0) (w071848 : B'.natDegree ≤ M) (hN : M + M + 3 ≤ N) :
    w868847 (fun _ => True) d N (A * C B') (B * B' * (X - C x₀) ^ 3) := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := hA
  refine ⟨?_, fun i => ?_, ?_, ?_, fun _ _ => trivial, fun _ => trivial⟩
  · exact (natDegree_mul_le.trans (by simp)).trans_lt h1
  · rw [coeff_mul_C]
    exact natDegree_mul_le.trans (by have := h2 i; omega)
  · exact mul_ne_zero (mul_ne_zero h3 hB') (pow_ne_zero _ (X_sub_C_ne_zero x₀))
  · refine natDegree_mul_le.trans ?_
    have h5 : (B * B').natDegree ≤ B.natDegree + B'.natDegree := natDegree_mul_le
    have w911673 : ((X - C x₀) ^ 3).natDegree = 3 := by rw [natDegree_pow, natDegree_X_sub_C]
    omega

theorem w798119 {L : Type} [Field L] [Algebra ℚ L] {d N : ℕ} {A : ℚ[X][X]} {B : ℚ[X]}
    (h : w868847 (fun _ => True) d N A B) :
    w868847 (fun _ => True) d N (A.map (mapRingHom (algebraMap ℚ L))) (B.map (algebraMap ℚ L)) := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := h
  refine ⟨natDegree_map_le.trans_lt h1, fun i => ?_, (Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).2 h3,
    natDegree_map_le.trans h4, fun _ _ => trivial, fun _ => trivial⟩
  rw [coeff_map, coe_mapRingHom]
  exact natDegree_map_le.trans (h2 i)

theorem w973709 {L : Type} [Field L] (f : ℚ →+* L) (a b : ℚ) (p : ℚ[X][X]) :
    (p.map (mapRingHom f)).evalEval (f a) (f b) = f (p.evalEval a b) := by
  rw [evalEval, evalEval, show (C (f b) : L[X]) = mapRingHom f (C b) by simp, eval_map, eval₂_at_apply,
    coe_mapRingHom, eval_map, eval₂_at_apply]

theorem w319597 {L : Type} [Field L] [Algebra ℚ L] (A : ℚ[X][X]) (B : ℚ[X]) (z : Fin 2 → ℤ) :
    v080867 (A.map (mapRingHom (algebraMap ℚ L))) (B.map (algebraMap ℚ L)) z = algebraMap ℚ L (v080867 A B z) := by
  have h0 : ((z 0 : ℤ) : L) = algebraMap ℚ L (z 0 : ℚ) := (map_intCast _ _).symm
  have h1 : ((z 1 : ℤ) : L) = algebraMap ℚ L (z 1 : ℚ) := (map_intCast _ _).symm
  rw [v080867, v080867, map_div₀, h0, h1, w973709, eval_map, eval₂_at_apply]

def w630483 (A A' : ℚ[X][X]) (B c : ℚ[X]) : ℚ[X][X] :=
  C B * A' ^ 2 - ∑ i ∈ Finset.range 4, C (C (c.coeff i)) * A ^ i * C B ^ (3 - i)

theorem w893165 {L : Type} [CommRing L] [Algebra ℚ L] (φ : ℚ[X][X] →+* L)
    (hφ : ∀ r : ℚ, φ (C (C r)) = algebraMap ℚ L r) {A A' : ℚ[X][X]} {B c : ℚ[X]} {t t' : L}
    (hc : c.natDegree = 3) (hA : φ A = φ (C B) * t) (hA' : φ A' = φ (C B) * t') :
    φ (w630483 A A' B c) = φ (C B) ^ 3 * (t' ^ 2 - aeval t c) := by
  rw [w630483, map_sub, map_mul, map_pow, map_sum, hA', aeval_eq_sum_range, hc]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, map_mul, map_pow, hφ, hA, Algebra.smul_def]
  ring

theorem w574149 {c : ℚ[X]} (w672386 : c.Monic) (hc3 : c.natDegree = 3) (hcs : c.Separable) :
    ∃ e : Fin 3 → AlgebraicClosure ℚ, Function.Injective e ∧
      ∀ t, (c.map (algebraMap ℚ (AlgebraicClosure ℚ))).eval t = ∏ a, (t - e a) := by
  classical
  set p := c.map (algebraMap ℚ (AlgebraicClosure ℚ))
  have w527694 : p.Monic := w672386.map _
  have hp3 : p.natDegree = 3 := by rw [natDegree_map, hc3]
  have hnd : p.roots.Nodup := nodup_roots hcs.map
  have hcard : p.roots.toFinset.card = 3 := by
    rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree, hp3]
  let σ := Finset.equivFinOfCardEq hcard
  refine ⟨fun a => (σ.symm a : AlgebraicClosure ℚ), Subtype.val_injective.comp σ.symm.injective, fun t => ?_⟩
  have key := prod_multiset_X_sub_C_of_monic_of_roots_card_eq w527694 IsAlgClosed.card_roots_eq_natDegree
  rw [Equiv.prod_comp σ.symm (fun r => t - (r : AlgebraicClosure ℚ)),
    Finset.prod_coe_sort p.roots.toFinset (fun r => t - r), Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
    hnd.dedup]
  conv_lhs => rw [← key]
  rw [eval_multiset_prod, Multiset.map_map]
  simp

end w093950

open w093950 in
theorem w677160 : w093950 := by
  intro hF K _ _ P x y x₀ y₀ ι n J T hP hm hK w795580 hb hT ⟨u, v, c, hu, w573381, w074567, w672386, hc3, hcs, huv⟩
  refine Or.inr (Or.inr ?_)
  have hu3 : w240716 ι 3 u := ⟨by have := hu.1; push_cast at this ⊢; omega, hu.2⟩
  obtain ⟨A₁, B₁, hA₁, hB₁⟩ := hF K P x y _ n hP hm hK w795580 (w624136 hb hu3)
  obtain ⟨A₂, B₂, hA₂, hB₂⟩ := hF K P x y _ n hP hm hK w795580 (w624136 hb w573381)
  have hn : 1 ≤ n := hm.natDegree_pos.trans_le w795580.1
  have hN : (n + 2) ^ 3 + (n + 2) ^ 3 + 3 ≤ (n + 2) ^ 4 := by
    have w353514 : 3 ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h3 : 3 * (n + 2) ^ 3 ≤ (n + 2) ^ 4 := by
      rw [show (n + 2) ^ 4 = (n + 2) * (n + 2) ^ 3 by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  set B := B₁ * B₂ * (X - C x₀) ^ 3 with w332491
  set A := A₁ * C B₂ with w948971
  set A' := A₂ * C B₁ with w518302
  have hfA : w868847 (fun _ => True) P.natDegree ((n + 2) ^ 4) A B :=
    w927491 hA₁ hA₂.2.2.1 hA₂.2.2.2.1 hN
  have w619321 : w868847 (fun _ => True) P.natDegree ((n + 2) ^ 4) A' B := by
    have h := w927491 (x₀ := x₀) hA₂ hA₁.2.2.1 hA₁.2.2.2.1 hN
    rwa [mul_comm B₂ B₁] at h
  have hB0 : B ≠ 0 := hfA.2.2.1
  have hAx : aevalAeval x y A = aevalAeval x y (C B) * u := by
    rw [w948971, map_mul, ← hB₁, aevalAeval_C, aevalAeval_C, w332491]
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C]
    ring
  have w769954 : aevalAeval x y A' = aevalAeval x y (C B) * v := by
    rw [w518302, map_mul, ← hB₂, aevalAeval_C, aevalAeval_C, w332491]
    simp only [map_mul, map_pow, map_sub, aeval_X, aeval_C]
    ring
  have w491196 : ∀ r : ℚ, (aevalAeval x y : ℚ[X][X] →ₐ[ℚ] K).toRingHom (C (C r)) = algebraMap ℚ K r := fun r => by
    simp
  have hQ : aevalAeval x y (w630483 A A' B c) = 0 := by
    have h := w893165 _ w491196 hc3 hAx w769954
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
    rw [h, huv, sub_self, mul_zero]
  have w157548 := w332404 hP hm hQ
  obtain ⟨e, he, w728137⟩ := w574149 w672386 hc3 hcs
  set f := algebraMap ℚ (AlgebraicClosure ℚ)
  let E : Finset ℤ := (T.image (fun z => z 0)).filter (fun r => B.eval (r : ℚ) = 0)
  refine ⟨A.map (mapRingHom f), A'.map (mapRingHom f), B.map f, e, E, w798119 hfA, w798119 w619321, ?_,
    he, fun _ => trivial, ?_, ?_⟩
  · intro c' h
    have hlc : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hB0
    have hc' : c' = f ((A.coeff 0).coeff B.natDegree / B.leadingCoeff) := by
      have h' := congrArg (fun p : (AlgebraicClosure ℚ)[X][X] => (p.coeff 0).coeff B.natDegree) h
      simp only [coeff_map, coe_mapRingHom, coeff_C_zero, coeff_C_mul] at h'
      rw [map_div₀, h', ← leadingCoeff, mul_div_cancel_right₀ _ ((map_ne_zero f).2 hlc)]
    set q := (A.coeff 0).coeff B.natDegree / B.leadingCoeff
    have w665042 : A = C (C q * B) := by
      apply Polynomial.map_injective (mapRingHom f) (Polynomial.map_injective f f.injective)
      rw [h, hc']
      simp [Polynomial.map_mul]
    have w434634 : aeval x B ≠ 0 := fun h0 => hm.transcendental ⟨B, hB0, h0⟩
    have hu' : u = algebraMap ℚ K q := by
      have h' := hAx
      rw [w665042, aevalAeval_C, aevalAeval_C, map_mul, aeval_C, mul_comm] at h'
      exact (mul_left_cancel₀ w434634 h').symm
    have hC : algebraMap ℚ (LaurentSeries ℚ) q = HahnSeries.C q :=
      DFunLike.congr_fun (RingHom.ext_rat (algebraMap ℚ (LaurentSeries ℚ)) (HahnSeries.C : ℚ →+* LaurentSeries ℚ)) q
    rw [hu', AlgHom.commutes, hC, HahnSeries.order_C] at w074567
    omega
  · calc E.card ≤ B.roots.toFinset.card :=
          Finset.card_le_card_of_injOn (fun r => (r : ℚ)) (fun r hr => ?_)
            (fun a _ b _ hab => Int.cast_injective hab)
      _ ≤ B.roots.card := Multiset.toFinset_card_le _
      _ ≤ B.natDegree := card_roots' B
      _ ≤ (n + 2) ^ 4 := hfA.2.2.2.1
    have hr' := (Finset.mem_filter.1 hr).2
    simpa [Multiset.mem_toFinset, mem_roots hB0] using hr'
  · intro z hz w332046
    have w552476 : B.eval (z 0 : ℚ) ≠ 0 := fun h => w332046 (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hz, h⟩)
    refine ⟨?_, ?_⟩
    · rw [← map_intCast f, eval_map, eval₂_at_apply]
      exact (map_ne_zero f).2 w552476
    · rw [w319597, w319597, ← w728137, eval_map, eval₂_at_apply, ← map_pow]
      congr 1
      have w000881 : ∀ r : ℚ, evalEvalRingHom (z 0 : ℚ) (z 1 : ℚ) (C (C r)) = algebraMap ℚ ℚ r := fun r => by simp
      have hCB : evalEvalRingHom (z 0 : ℚ) (z 1 : ℚ) (C B) = B.eval (z 0 : ℚ) := by simp
      have w057364 : ∀ D : ℚ[X][X], evalEvalRingHom (z 0 : ℚ) (z 1 : ℚ) D =
          evalEvalRingHom (z 0 : ℚ) (z 1 : ℚ) (C B) * v080867 D B z := fun D => by
        rw [hCB, v080867, coe_evalEvalRingHom, mul_div_cancel₀ _ w552476]
      have h := w893165 _ w000881 hc3 (w057364 A) (w057364 A')
      rw [← modByMonic_add_div (w630483 A A' B c) P, w157548, zero_add, map_mul, coe_evalEvalRingHom,
        (hT z hz).2, zero_mul, evalEval_C] at h
      have h3 := (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero 3 w552476)
      rw [sub_eq_zero] at h3
      rw [h3, coe_aeval_eq_eval]

end w387988.w530595

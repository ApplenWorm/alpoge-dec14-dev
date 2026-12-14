module
public import P.M15303

@[expose] public section

noncomputable section
namespace w387988.w530595
open Polynomial IntermediateField Module w387988.w897473

variable {K : Type} [Field K] [Algebra ℚ K]

attribute [-instance] DivisionRing.toRatAlgebra

private lemma w906233 {Ω : Type} [Field Ω] [Algebra ℚ Ω] (x y : Ω) (p : ℚ[X][X]) :
    aevalAeval x y p = p.eval₂ (aeval x : ℚ[X] →ₐ[ℚ] Ω).toRingHom y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, eval₂_add]
  | monomial n a => simp [aevalAeval]

private lemma w354607 {P : ℚ[X][X]} {x y : K} (hm : w887255 P x y)
    {R : ℚ[X][X]} (hR : R.natDegree < P.natDegree) (h : aevalAeval x y R = 0) : R = 0 := by
  by_contra w713276
  let φ : ℚ[X] →+* ℚ⟮x⟯ := (aeval (AdjoinSimple.gen ℚ x)).toRingHom
  have w827762 : ∀ a, algebraMap ℚ⟮x⟯ K (φ a) = aeval x a := fun a => by
    simp only [φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra ha0
    exact hm.transcendental ⟨a, ha0, by rw [← w827762, ha, map_zero]⟩
  have hR' : R.map φ ≠ 0 := by rwa [Ne, Polynomial.map_eq_zero_iff hφ]
  have w432456 : aeval y (R.map φ) = 0 := by
    rw [aeval_def, eval₂_map, w906233] at *
    convert h using 2
    exact RingHom.ext fun a => w827762 a
  have htop : ℚ⟮x⟯⟮y⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := ℚ), adjoin_simple_adjoin_simple]
    exact hm.adjoin_eq
  have hint : IsIntegral ℚ⟮x⟯ y := (isAlgebraic_iff_isIntegral).mp ⟨_, hR', w432456⟩
  have h1 : finrank ℚ⟮x⟯ K = (minpoly ℚ⟮x⟯ y).natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, htop, finrank_top']
  have h2 := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero ℚ⟮x⟯ y hR' w432456)
  have h3 : (R.map φ).natDegree ≤ R.natDegree := natDegree_map_le
  rw [← hm.natDegree_eq] at h1
  omega

private lemma w417472 {P : ℚ[X][X]} {x y : K} (hm : w887255 P x y) : aevalAeval x y P = 0 := by
  rw [w906233]; exact hm.root

private lemma w437866 {P : ℚ[X][X]} {x y : K} (hm : w887255 P x y) (hP : P.Monic) {H : ℚ[X][X]}
    (h : aevalAeval x y H = 0) {Ω : Type} [Field Ω] [Algebra ℚ Ω] {u v : Ω} (hP0 : aevalAeval u v P = 0) :
    aevalAeval u v H = 0 := by
  have hsplit := modByMonic_add_div H P
  have hP1 : P ≠ 1 := fun h1 => by simpa [h1] using hm.natDegree_pos
  have hR : H %ₘ P = 0 := by
    refine w354607 hm (natDegree_modByMonic_lt H hP hP1) ?_
    rw [← hsplit, map_add, map_mul, w417472 hm, zero_mul, add_zero] at h
    exact h
  rw [← hsplit, hR, zero_add, map_mul, hP0, zero_mul]

private def w149695 (g A : ℚ[X][X]) (B : ℚ[X]) (D : ℕ) : ℚ[X][X] :=
  ∑ i ∈ Finset.range (D + 1), C (g.coeff i) * A ^ i * C (B ^ (D - i))

private lemma w806257 {Ω : Type} [Field Ω] [Algebra ℚ Ω] (g A : ℚ[X][X]) (B : ℚ[X]) {D : ℕ}
    (hD : g.natDegree ≤ D) (u v : Ω) (hB : aeval u B ≠ 0) :
    aevalAeval u v (w149695 g A B D) = aeval u B ^ D * aevalAeval u (aevalAeval u v A / aeval u B) g := by
  rw [w906233 u (aevalAeval u v A / aeval u B), eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hD),
    Finset.mul_sum, w149695, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [map_mul, map_mul, map_pow, aevalAeval_C, aevalAeval_C, map_pow, div_pow]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← Nat.add_sub_cancel' hi, pow_add, Nat.add_sub_cancel_left]
  field_simp

private lemma transfer {P : ℚ[X][X]} {x y : K} (hm : w887255 P x y) (hP : P.Monic) {g G A : ℚ[X][X]} {B : ℚ[X]}
    {D : ℕ} (hD : g.natDegree ≤ D) (hB : aeval x B ≠ 0)
    (h : aevalAeval x (aevalAeval x y A / aeval x B) g = aevalAeval x y G)
    {Ω : Type} [Field Ω] [Algebra ℚ Ω] {u v : Ω} (hP0 : aevalAeval u v P = 0) (w955620 : aeval u B ≠ 0) :
    aevalAeval u (aevalAeval u v A / aeval u B) g = aevalAeval u v G := by
  have key : ∀ {L : Type} [Field L] [Algebra ℚ L] (u v : L), aeval u B ≠ 0 →
      aevalAeval u v (w149695 g A B D - G * C (B ^ D)) =
        aeval u B ^ D * (aevalAeval u (aevalAeval u v A / aeval u B) g - aevalAeval u v G) := by
    intro L _ _ u v hu
    rw [map_sub, w806257 g A B hD u v hu, map_mul, aevalAeval_C, map_pow]
    ring
  have h1 := w437866 hm hP (H := w149695 g A B D - G * C (B ^ D))
    (by rw [key x y hB, h, sub_self, mul_zero]) hP0
  rw [key u v w955620] at h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ w955620))

private def w617844 (t : K) (ht : Transcendental ℚ t) (htop : ℚ⟮t⟯ = ⊤) : RatFunc ℚ ≃ₐ[ℚ] K :=
  (RatFunc.algEquivOfTranscendental t ht).trans ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)

private lemma w839656 (t : K) (ht : Transcendental ℚ t) (htop : ℚ⟮t⟯ = ⊤) (q : ℚ[X]) :
    w617844 t ht htop (algebraMap ℚ[X] (RatFunc ℚ) q) = aeval t q := by
  simp [w617844]

private lemma w666808 (e : RatFunc ℚ ≃ₐ[ℚ] K) (u : RatFunc ℚ) :
    finrank ℚ⟮e u⟯ K = max u.num.natDegree u.denom.natDegree := by
  rw [← RatFunc.finrank_eq_max_natDegree]
  have w428092 : ℚ⟮u⟯.map e.toAlgHom = ℚ⟮e u⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  let i : ℚ⟮u⟯ ≃+* ℚ⟮e u⟯ :=
    ((IntermediateField.equivMap ℚ⟮u⟯ e.toAlgHom).trans (IntermediateField.equivOfEq w428092)).toRingEquiv
  exact (Algebra.finrank_eq_of_equiv_equiv i e.toRingEquiv (by ext a; rfl)).symm

private lemma w515638 (c : ℚ) : algebraMap ℚ (LaurentSeries ℚ) c = HahnSeries.single 0 c := by
  rw [show algebraMap ℚ (LaurentSeries ℚ) c = HahnSeries.C c by simp, HahnSeries.C_apply]

private lemma w761762 {c : ℚ} (hc : c ≠ 0) : (algebraMap ℚ (LaurentSeries ℚ) c).orderTop = 0 := by
  rw [w515638]
  exact HahnSeries.orderTop_single hc

private lemma w068952 {σ : LaurentSeries ℚ} (hσ : σ.orderTop = ((-1 : ℤ) : WithTop ℤ)) (q : ℚ[X])
    (hq : q ≠ 0) : (aeval σ q).orderTop = ((-(q.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  induction h : q.natDegree using Nat.strong_induction_on generalizing q with
  | _ m ih =>
  have hlead : (aeval σ (C q.leadingCoeff * X ^ q.natDegree)).orderTop = ((-(m : ℤ) : ℤ) : WithTop ℤ) := by
    rw [map_mul, map_pow, aeval_C, aeval_X, ← HahnSeries.addVal_apply, AddValuation.map_mul,
      AddValuation.map_pow, HahnSeries.addVal_apply, HahnSeries.addVal_apply,
      w761762 (leadingCoeff_ne_zero.mpr hq), hσ, h, zero_add, ← WithTop.coe_nsmul]
    simp
  have hsplit : aeval σ q = aeval σ q.eraseLead + aeval σ (C q.leadingCoeff * X ^ q.natDegree) := by
    rw [← map_add, eraseLead_add_C_mul_X_pow]
  rcases eq_or_ne q.eraseLead 0 with he | he
  · rw [hsplit, he, map_zero, zero_add, hlead]
  · have hlt := (eraseLead_natDegree_lt_or_eraseLead_eq_zero q).resolve_right he
    rw [h] at hlt
    rw [hsplit, add_comm, HahnSeries.orderTop_add_eq_left, hlead]
    rw [hlead, ih _ hlt _ he rfl, WithTop.coe_lt_coe]
    omega

private lemma w047365 {ι : K →ₐ[ℚ] LaurentSeries ℚ} {x s : K} (hx : 0 ≤ (ι x).orderTop)
    (hs : (ι s).orderTop = ((-1 : ℤ) : WithTop ℤ)) {p r : ℚ[X]} (hp : p ≠ 0) (hr : r ≠ 0)
    (h : x * aeval s r = aeval s p) : p.natDegree ≤ r.natDegree := by
  have h1 := congrArg (fun u => (ι u).orderTop) h
  simp only [map_mul, ← aeval_algHom_apply] at h1
  rw [← HahnSeries.addVal_apply, AddValuation.map_mul, HahnSeries.addVal_apply, HahnSeries.addVal_apply,
    w068952 hs r hr, w068952 hs p hp] at h1
  induction h2 : (ι x).orderTop using WithTop.recTopCoe with
  | top => rw [h2, WithTop.top_add] at h1; exact absurd h1 WithTop.top_ne_coe
  | coe k =>
    rw [h2] at h1 hx
    rw [← WithTop.coe_add, WithTop.coe_inj] at h1
    rw [WithTop.coe_nonneg] at hx
    omega

private lemma w488694 {ι : K →ₐ[ℚ] LaurentSeries ℚ} {x y : K} {x₀ y₀ : ℚ}
    (hb : w863326 ι x y x₀ y₀) : 0 ≤ (ι x).orderTop := by
  have h : ι x = HahnSeries.single 1 1 + HahnSeries.single 0 x₀ := by
    rw [← hb.1, map_sub, AlgHom.commutes, w515638, sub_add_cancel]
  rw [h, ← HahnSeries.addVal_apply]
  refine le_trans (le_min ?_ ?_) ((HahnSeries.addVal ℤ ℚ).map_add _ _)
  · rw [HahnSeries.addVal_apply]; exact le_trans (by norm_num) HahnSeries.orderTop_single_le
  · rw [HahnSeries.addVal_apply]; exact HahnSeries.orderTop_single_le

private lemma w713358 {O : ValuationSubring K} (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) {s : K} (hs : s ∈ O)
    (q : ℚ[X]) : aeval s q ∈ O := by
  induction q using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact hO a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a _ =>
    rw [map_mul, map_pow, aeval_C, aeval_X]
    exact mul_mem (hO a) (pow_mem hs _)

private lemma w688686 {ι : K →ₐ[ℚ] LaurentSeries ℚ} {x y s : K} {x₀ y₀ : ℚ} (hb : w863326 ι x y x₀ y₀)
    (hs1 : w240716 ι 1 s) (w344415 : (ι s).order = -1) (O : ValuationSubring K)
    (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) :
    s * (x - algebraMap ℚ K x₀) ∈ O ∨ (x ∉ O ∧ s * (x - algebraMap ℚ K x₀) / x ^ 3 ∈ O) := by
  rcases hs1.2 O hO with w290170 | w751357
  · by_cases hf : s * (x - algebraMap ℚ K x₀) ∈ O
    · exact Or.inl hf
    have hx : x ∉ O := fun hx => hf (mul_mem w290170 (sub_mem hx (hO x₀)))
    have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ zero_mem O)
    have hxi : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
    refine Or.inr ⟨hx, ?_⟩
    have : s * (x - algebraMap ℚ K x₀) / x ^ 3 = s * (x⁻¹ ^ 2 - algebraMap ℚ K x₀ * x⁻¹ ^ 3) := by
      field_simp
    rw [this]
    exact mul_mem w290170 (sub_mem (pow_mem hxi _) (mul_mem (hO x₀) (pow_mem hxi _)))
  · left
    rw [w751357, map_mul, hb.1]
    have hs0 : ι s ≠ 0 := fun h0 => by rw [h0, HahnSeries.order_zero] at w344415; exact absurd w344415 (by norm_num)
    rw [HahnSeries.order_mul_of_ne_zero, w344415, HahnSeries.order_single one_ne_zero]
    · norm_num
    · refine mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.mpr hs0) ?_
      rw [HahnSeries.leadingCoeff_ne_zero]; exact HahnSeries.single_ne_zero one_ne_zero

private lemma w246369 {x s : K} {a : ℚ} {p : ℚ[X]} {m : ℕ} (hm : 1 ≤ m) (hpa : p.eval a ≠ 0)
    (h : x * (s - algebraMap ℚ K a) ^ m = aeval s p) (O : ValuationSubring K)
    (hO : ∀ c : ℚ, algebraMap ℚ K c ∈ O) :
    (s - algebraMap ℚ K a)⁻¹ ∈ O ∨ (x ∉ O ∧ (s - algebraMap ℚ K a)⁻¹ / x ^ 3 ∈ O) := by
  set w := s - algebraMap ℚ K a with hw
  by_cases hwi : w⁻¹ ∈ O
  · exact Or.inl hwi
  right
  set v := O.valuation
  have hw0 : w ≠ 0 := fun h0 => hwi (by rw [h0, inv_zero]; exact zero_mem O)
  have w322930 : w ∈ O := (O.mem_or_inv_mem w).resolve_right hwi
  have w290170 : s ∈ O := by
    have := add_mem w322930 (hO a); rwa [hw, sub_add_cancel] at this
  have hvw : v w < 1 := by
    refine lt_of_not_ge fun h1 => hwi ?_
    rw [← O.valuation_le_one_iff, map_inv₀]
    exact (inv_le_one₀ (lt_of_lt_of_le zero_lt_one h1)).mpr h1
  have hvc : v (algebraMap ℚ K (p.eval a)) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).mpr (hO _)) ?_
    have h2 := (O.valuation_le_one_iff _).mpr (hO (p.eval a)⁻¹)
    rw [map_inv₀, map_inv₀] at h2
    have hpos : 0 < v (algebraMap ℚ K (p.eval a)) := by
      rw [zero_lt_iff, Valuation.ne_zero_iff, _root_.map_ne_zero]; exact hpa
    exact (inv_le_one₀ hpos).mp h2
  have hps : v (aeval s p) = 1 := by
    have w157548 := modByMonic_add_div p (X - C a)
    rw [modByMonic_X_sub_C_eq_C_eval] at w157548
    have hlt : v (w * aeval s (p /ₘ (X - C a))) < v (algebraMap ℚ K (p.eval a)) := by
      rw [map_mul, hvc]
      exact mul_lt_one_of_lt_of_le hvw ((O.valuation_le_one_iff _).mpr (w713358 hO w290170 _))
    rw [← w157548, map_add, map_mul, aeval_C, map_sub, aeval_X, aeval_C, ← hw,
      Valuation.map_add_eq_of_lt_left _ hlt, hvc]
  have hx : v x * v w ^ m = 1 := by rw [← map_pow, ← map_mul, h, hps]
  have w167477 : v w ≠ 0 := by rw [Valuation.ne_zero_iff]; exact hw0
  have hxv : v x = (v w ^ m)⁻¹ := eq_inv_of_mul_eq_one_left hx
  refine ⟨fun w538510 => ?_, ?_⟩
  · have h1 : v x ≤ 1 := (O.valuation_le_one_iff _).mpr w538510
    have h2 : v w ^ m < 1 := pow_lt_one₀ zero_le hvw (by omega)
    have := lt_of_le_of_lt (mul_le_of_le_one_left zero_le h1) h2
    rw [hx] at this; exact lt_irrefl _ this
  · rw [← O.valuation_le_one_iff, map_div₀, map_inv₀, map_pow, hxv, inv_pow, div_inv_eq_mul, ← pow_mul]
    obtain ⟨k, hk⟩ : ∃ k, m * 3 = k + 1 := ⟨m * 3 - 1, by omega⟩
    rw [hk, pow_succ]
    show (v w)⁻¹ * (v w ^ k * v w) ≤ 1
    rw [mul_comm, mul_assoc, mul_inv_cancel₀ w167477, mul_one]
    exact pow_le_one₀ zero_le hvw.le

private lemma w894578 {F : ℚ[X][X]} (hF : F.Monic) (hd : 0 < F.natDegree) {D : ℕ}
    (hD : ∀ i, (F.coeff i).natDegree ≤ D) {q : ℚ[X]} (h : F.eval q = 0) : q.natDegree ≤ D := by
  by_contra hlt
  push Not at hlt
  have hsum : F.eval q = ∑ i ∈ Finset.range F.natDegree, F.coeff i * q ^ i + q ^ F.natDegree := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hF.coeff_natDegree, one_mul]
  obtain ⟨M, hM⟩ : ∃ M, F.natDegree * q.natDegree = M := ⟨_, rfl⟩
  have hpos : 0 < M := hM ▸ Nat.mul_pos hd (by omega)
  have w800715 : (∑ i ∈ Finset.range F.natDegree, F.coeff i * q ^ i).natDegree < (q ^ F.natDegree).natDegree := by
    rw [natDegree_pow, hM]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := M - 1) fun i hi => ?_) (by omega)
    have hi : i + 1 ≤ F.natDegree := Finset.mem_range.mp hi
    have h1 := Nat.mul_le_mul_right q.natDegree hi
    rw [add_mul, one_mul, hM] at h1
    refine (natDegree_mul_le).trans ?_
    have h2 := natDegree_pow_le (p := q) (n := i)
    have h3 := hD i
    omega
  rw [hsum] at h
  have h4 := natDegree_add_eq_right_of_natDegree_lt w800715
  rw [h, natDegree_zero, natDegree_pow, hM] at h4
  omega

private lemma w227272 {Ω : Type} [Field Ω] [Algebra ℚ Ω] (u w : Ω) (p : ℚ[X]) :
    aevalAeval u w (p.map C) = aeval w p := by
  rw [w906233, eval₂_map, aeval_def]
  congr 1
  ext c
  simp

private lemma w174136 {P : ℚ[X][X]} {x y t : K} {n N : ℕ} (hm : w887255 P x y) (hP : P.Monic)
    (w795580 : w027929 P n) (htop : ℚ⟮t⟯ = ⊤) {A : ℚ[X][X]} {B : ℚ[X]} (hB0 : B ≠ 0) (hBN : B.natDegree ≤ N)
    (hA : aeval x B * t = aevalAeval x y A) {p : ℚ[X]} (hx : aeval t p = x) (hpn : p.natDegree ≤ n)
    (hN : n ≤ N) (hnN : n * n ≤ N) : w092549 P N := by
  have w592256 := transcendental_aeval_iff.mp (hx ▸ hm.transcendental)
  set e := w617844 t w592256.1 htop
  have he : ∀ q, e (algebraMap ℚ[X] (RatFunc ℚ) q) = aeval t q := w839656 t w592256.1 htop
  let ψ : ℚ[X] →+* ℚ[X] := (aeval p).toRingHom
  have hψ : ((e : RatFunc ℚ →+* K).comp (algebraMap ℚ[X] (RatFunc ℚ))).comp ψ =
      (aeval x : ℚ[X] →ₐ[ℚ] K).toRingHom := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [ψ]
    · simp [ψ, he, hx]
  have w432456 : (P.map ψ).eval₂ (algebraMap ℚ[X] (RatFunc ℚ)) (e.symm y) = 0 := by
    apply e.injective
    have := Polynomial.hom_eval₂ (P.map ψ) (algebraMap ℚ[X] (RatFunc ℚ)) (e : RatFunc ℚ →+* K) (e.symm y)
    rw [eval₂_map (g := (e : RatFunc ℚ →+* K).comp (algebraMap ℚ[X] (RatFunc ℚ))), hψ] at this
    rw [map_zero]
    refine this.trans ?_
    rw [show (e : RatFunc ℚ →+* K) (e.symm y) = y from e.apply_symm_apply y]
    exact hm.root
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp ⟨_, hP.map ψ, w432456⟩
  have hy : aeval t q = y := by rw [← he, hq, AlgEquiv.apply_symm_apply]
  have w205586 : (P.map ψ).eval q = 0 := by
    apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
    rw [← eval₂_at_apply, hq, w432456, map_zero]
  have w516914 : q.natDegree ≤ n * n := by
    refine w894578 (hP.map ψ) (by rw [hP.natDegree_map]; exact hm.natDegree_pos) (fun i => ?_) w205586
    rw [coeff_map]
    show ((aeval p) (P.coeff i)).natDegree ≤ n * n
    rw [← comp_eq_aeval]
    exact natDegree_comp_le.trans (Nat.mul_le_mul (w795580.2 i) hpn)
  have w434634 : aeval x B ≠ 0 := fun h => hm.transcendental ⟨B, hB0, h⟩
  have ht : t = aevalAeval x y A / aeval x B := by rw [← hA, mul_div_cancel_left₀ _ w434634]
  have hp0 : 0 < p.natDegree := by
    by_contra h0
    push Not at h0
    apply w592256.2
    rw [eq_C_of_natDegree_le_zero h0, ← algebraMap_eq]
    exact isAlgebraic_algebraMap _
  refine ⟨A, B, p, q, hB0, hBN, hp0, hpn.trans hN, w516914.trans hnN, fun Ω _ _ u v hP0 w955620 => ⟨?_, ?_⟩⟩
  · let : Algebra ℚ Ω := DivisionRing.toRatAlgebra
    have := transfer hm hP (g := p.map C) (G := C X) natDegree_map_le w434634
      (by rw [w227272, ← ht, hx, aevalAeval_X]) hP0 w955620
    rwa [w227272, aevalAeval_X] at this
  · let : Algebra ℚ Ω := DivisionRing.toRatAlgebra
    have := transfer hm hP (g := q.map C) (G := X) natDegree_map_le w434634
      (by rw [w227272, ← ht, hy, aevalAeval_Y]) hP0 w955620
    rwa [w227272, aevalAeval_Y] at this

private lemma w144647 {r : ℚ[X]} (hr : r.Monic) (h1 : 1 ≤ r.natDegree)
    (h : ¬ ∃ α β : AlgebraicClosure ℚ, α ≠ β ∧ (r.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsRoot α ∧
      (r.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsRoot β) : ∃ a : ℚ, r = (X - C a) ^ r.natDegree := by
  set φ := algebraMap ℚ (AlgebraicClosure ℚ)
  set R := r.map φ
  set m := r.natDegree
  have hR : R.Monic := hr.map φ
  have w795580 : R.natDegree = m := hr.natDegree_map φ
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root R (by rw [degree_eq_natDegree hR.ne_zero, w795580]; exact_mod_cast (by omega))
  have w264725 : ∀ b ∈ R.roots, b = α := fun b hb => by
    by_contra w713276
    exact h ⟨b, α, w713276, (mem_roots hR.ne_zero).mp hb, hα⟩
  have hroots : R.roots = Multiset.replicate m α :=
    Multiset.eq_replicate.mpr ⟨IsAlgClosed.card_roots_eq_natDegree.trans w795580, w264725⟩
  have w924505 : R = (X - C α) ^ m := by
    have := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hR IsAlgClosed.card_roots_eq_natDegree
    rw [hroots, Multiset.map_replicate, Multiset.prod_replicate] at this
    exact this.symm
  have hcoeff := congrArg (fun F => F.coeff (m - 1)) w924505
  simp only [R, coeff_map, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow] at hcoeff
  rw [show m - (m - 1) = 1 by omega, pow_one, Nat.choose_symm (by omega), Nat.choose_one_right] at hcoeff
  have hm0 : (m : AlgebraicClosure ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα' : α = φ (-(r.coeff (m - 1)) / m) := by
    rw [map_div₀, map_neg, map_natCast, hcoeff]
    field_simp
  refine ⟨-(r.coeff (m - 1)) / m, Polynomial.map_injective φ φ.injective ?_⟩
  change R = _
  rw [w924505, hα', Polynomial.map_pow, Polynomial.map_sub, map_X, map_C]

private lemma w843080 {P : ℚ[X][X]} {x y s : K} {N : ℕ} {J : ℝ} {T : Finset (Fin 2 → ℤ)} (hm : w887255 P x y)
    (hP : P.Monic) (hT : w756211 P J T) (hs : Transcendental ℚ s) {A : ℚ[X][X]} {B : ℚ[X]}
    (hA : A.natDegree < P.natDegree) (w539986 : ∀ i, (A.coeff i).natDegree ≤ N) (hB0 : B ≠ 0) (hBN : B.natDegree ≤ N)
    (hAB : aeval x B * s = aevalAeval x y A) {p r : ℚ[X]} (hxr : x * aeval s r = aeval s p)
    (hcop : IsCoprime p r) (w237598 : p.natDegree ≤ N) (hrN : r.natDegree ≤ N) {α β : AlgebraicClosure ℚ}
    (hαβ : α ≠ β) (hα : (r.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsRoot α)
    (hβ : (r.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsRoot β) :
    w993515 (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree N T := by
  set φ := algebraMap ℚ (AlgebraicClosure ℚ)
  set R := r.map φ
  set Q := R /ₘ (X - C α)
  have w582426 : R = (X - C α) * Q := (mul_divByMonic_eq_iff_isRoot.mpr hα).symm
  have w362303 : Q.IsRoot β := by
    have := hβ
    rw [w582426, IsRoot, eval_mul, eval_sub, eval_X, eval_C] at this
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hαβ.symm)
  set r₁ := Q /ₘ (X - C β)
  have w669174 : Q = (X - C β) * r₁ := (mul_divByMonic_eq_iff_isRoot.mpr w362303).symm
  have hp_ne : ∀ γ, R.IsRoot γ → (p.map φ).eval γ ≠ 0 := by
    intro γ hγ h0
    obtain ⟨u, v, huv⟩ := hcop
    have := congrArg (fun w => (w.map φ).eval γ) huv
    simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, Polynomial.map_one, eval_one] at this
    rw [h0, hγ.eq_zero, mul_zero, mul_zero, add_zero] at this
    exact zero_ne_one this
  have w434634 : aeval x B ≠ 0 := fun h => hm.transcendental ⟨B, hB0, h⟩
  have w774745 : s = aevalAeval x y A / aeval x B := by rw [← hAB, mul_div_cancel_left₀ _ w434634]
  have hφ : Function.Injective φ := φ.injective
  refine ⟨A.map (mapRingHom φ), B.map φ, p.map φ, r₁, α, β, B.roots.toFinset.image fun q => ⌊q⌋,
    ⟨(natDegree_map_le).trans_lt hA, fun i => ?_, (Polynomial.map_ne_zero_iff hφ).mpr hB0,
      (natDegree_map_le).trans hBN, fun _ _ => trivial, fun _ => trivial⟩, fun c hc => ?_, hαβ, hp_ne α hα,
    hp_ne β hβ, (natDegree_map_le).trans w237598, ?_, trivial, trivial, fun _ => ⟨trivial, trivial⟩, ?_, ?_⟩
  · rw [coeff_map, coe_mapRingHom]; exact natDegree_map_le.trans (w539986 i)
  · have hb : B.coeff B.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hB0
    have h1 := congrArg (fun F => (F.coeff 0).coeff B.natDegree) hc
    simp only [coeff_map, coe_mapRingHom, coeff_C_zero, coeff_C_mul] at h1
    obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = (A.coeff 0).coeff B.natDegree / B.coeff B.natDegree := ⟨_, rfl⟩
    have hc' : c = φ c₀ := by
      rw [hc₀, map_div₀, h1, mul_div_cancel_right₀ _ ((map_ne_zero φ).mpr hb)]
    have hA' : A = C (C c₀ * B) := by
      apply Polynomial.map_injective (mapRingHom φ) (Polynomial.map_injective φ hφ)
      rw [hc, hc']
      simp [Polynomial.map_mul]
    apply hs
    refine ⟨X - C c₀, X_sub_C_ne_zero _, ?_⟩
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero]
    apply mul_left_cancel₀ w434634
    rw [hAB, hA', aevalAeval_C, map_mul, aeval_C, mul_comm]
  · have h1 : r₁.natDegree ≤ R.natDegree := by
      rw [natDegree_divByMonic _ (monic_X_sub_C β), natDegree_divByMonic _ (monic_X_sub_C α)]; omega
    exact h1.trans (natDegree_map_le.trans hrN)
  · exact (Finset.card_image_le.trans (Multiset.toFinset_card_le _)).trans ((card_roots' B).trans hBN)
  intro z hz w332046
  have w670538 : B.eval (z 0 : ℚ) ≠ 0 := by
    intro h0
    apply w332046
    rw [Finset.mem_image]
    exact ⟨(z 0 : ℚ), Multiset.mem_toFinset.mpr ((mem_roots hB0).mpr h0), Int.floor_intCast _⟩
  have w421561 : (B.map φ).eval (z 0 : AlgebraicClosure ℚ) = φ (B.eval (z 0 : ℚ)) := by
    rw [← map_intCast φ, eval_map, eval₂_at_apply]
  have w107972 : v080867 (A.map (mapRingHom φ)) (B.map φ) z = φ (A.evalEval (z 0 : ℚ) (z 1 : ℚ) / B.eval (z 0 : ℚ)) := by
    rw [v080867, w421561, map_div₀, ← map_mapRingHom_evalEval, map_intCast, map_intCast]
  refine ⟨by rw [w421561]; exact (map_ne_zero φ).mpr w670538, ?_⟩
  have hP0 : aevalAeval (z 0 : ℚ) (z 1 : ℚ) P = 0 := by
    rw [coe_aevalAeval_eq_evalEval]; exact (hT z hz).2
  have hg : (C X * r.map C - p.map C).natDegree ≤ max p.natDegree r.natDegree := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (le_max_right _ _))
    · exact natDegree_map_le.trans (le_max_left _ _)
  have key := transfer hm hP (g := C X * r.map C - p.map C) (G := 0) hg w434634
    (by rw [← w774745, map_sub, map_mul, aevalAeval_X, w227272, w227272, hxr, sub_self, map_zero])
    hP0 (by rw [coe_aeval_eq_eval]; exact w670538)
  rw [map_sub, map_mul, aevalAeval_X, w227272, w227272, map_zero, sub_eq_zero,
    coe_aevalAeval_eq_evalEval] at key
  simp only [coe_aeval_eq_eval] at key
  have w362322 := congrArg φ key
  rw [map_mul, ← eval₂_at_apply, ← eval₂_at_apply, ← eval_map, ← eval_map, map_intCast] at w362322
  have hR' : r.map φ = (X - C α) * ((X - C β) * r₁) := by rw [← w669174]; exact w582426
  rw [w107972, ← w362322, hR']
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  ring

theorem w351148 : w964732 := by
  intro hfr K _ _ P x y x₀ y₀ ι n J T hP hm hc w795580 hb hT ⟨s, hs1, w344415, w874173⟩
  have hd : P.natDegree ≤ n := w795580.1
  have h3 : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h4 : (n + 2) ^ 4 = (n + 2) ^ 3 * (n + 2) := pow_succ _ _
  have hN1 : (n + 2) ^ 3 + 1 ≤ (n + 2) ^ 4 := by rw [h4]; nlinarith
  have hN2 : n * n ≤ (n + 2) ^ 4 := by
    have : (n + 2) ^ 3 = (n + 2) * (n + 2) * (n + 2) := by ring
    rw [h4, this]; nlinarith
  have w360284 : n ≤ (n + 2) ^ 4 := by nlinarith
  have hs0 : ι s ≠ 0 := fun h0 => by rw [h0, HahnSeries.order_zero] at w344415; exact absurd w344415 (by norm_num)
  have w941848 : (ι s).orderTop = ((-1 : ℤ) : WithTop ℤ) := by
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hs0, w344415]
  have hst : Transcendental ℚ s := by
    intro halg
    apply hm.transcendental
    have h1 := IntermediateField.adjoin.finiteDimensional halg.isIntegral
    rw [w874173] at h1
    have : FiniteDimensional ℚ K := (IntermediateField.topEquiv (F := ℚ) (E := K)).toLinearEquiv.finiteDimensional
    exact Algebra.IsAlgebraic.isAlgebraic x
  have hx0 : x ≠ 0 := fun h0 => hm.transcendental (h0 ▸ isAlgebraic_zero)
  set e := w617844 s hst w874173
  have hxf : e (e.symm x) = x := e.apply_symm_apply x
  set p := (e.symm x).num
  set r := (e.symm x).denom
  have hr0 : r ≠ 0 := (e.symm x).denom_ne_zero
  have hrs : aeval s r ≠ 0 := fun h => hst ⟨_, hr0, h⟩
  have hxr : x * aeval s r = aeval s p := by
    have := congrArg e (RatFunc.num_div_denom (e.symm x))
    rw [map_div₀, w839656, w839656, hxf] at this
    rw [← this, div_mul_cancel₀ _ hrs]
  have hmax : max p.natDegree r.natDegree = P.natDegree := by
    rw [← w666808 e (e.symm x), hxf, hm.natDegree_eq]
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hxr
    exact mul_ne_zero hx0 hrs hxr
  have hpr : p.natDegree ≤ r.natDegree :=
    w047365 (w488694 hb) w941848 hp0 hr0 hxr
  obtain ⟨A, B, w762077, hAB⟩ := hfr K P x y (s * (x - algebraMap ℚ K x₀)) n hP hm hc w795580 (w688686 hb hs1 w344415)
  by_cases h2 : ∃ α β : AlgebraicClosure ℚ, α ≠ β ∧ (r.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsRoot α ∧
      (r.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsRoot β
  · obtain ⟨α, β, hαβ, hα, hβ⟩ := h2
    right; left
    have hBN : (B * (X - C x₀)).natDegree ≤ (n + 2) ^ 4 := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X_sub_C]
      have := w762077.2.2.2.1
      omega
    refine w843080 hm hP hT hst w762077.1 (fun i => (w762077.2.1 i).trans (by omega))
      (mul_ne_zero w762077.2.2.1 (X_sub_C_ne_zero x₀)) hBN ?_ hxr (RatFunc.isCoprime_num_denom _) (by omega)
      (by omega) hαβ hα hβ
    rw [← hAB, map_mul, map_sub, aeval_X, aeval_C]
    ring
  · left
    have hm1 : 1 ≤ r.natDegree := by have := hm.natDegree_pos; omega
    obtain ⟨a, ha⟩ := w144647 (RatFunc.monic_denom _) hm1 h2
    obtain ⟨m, hm'⟩ : ∃ m, r.natDegree = m := ⟨_, rfl⟩
    rw [hm'] at ha hm1 hpr
    change r = (X - C a) ^ m at ha
    have hra : r.IsRoot a := by
      rw [IsRoot, ha, eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow (by omega)]
    have hpa : p.eval a ≠ 0 := by
      intro h0
      obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom (e.symm x)
      have := congrArg (eval a) huv
      rw [eval_add, eval_mul, eval_mul, eval_one, h0, hra.eq_zero, mul_zero, mul_zero, add_zero] at this
      exact zero_ne_one this
    have hxa : x * (s - algebraMap ℚ K a) ^ m = aeval s p := by
      rw [← hxr, ha, map_pow, map_sub, aeval_X, aeval_C]
    obtain ⟨A₂, B₂, w430824, w341143⟩ :=
      hfr K P x y (s - algebraMap ℚ K a)⁻¹ n hP hm hc w795580 (w246369 hm1 hpa hxa)
    have htop : ℚ⟮(s - algebraMap ℚ K a)⁻¹⟯ = ⊤ := by
      rw [eq_top_iff, ← w874173, IntermediateField.adjoin_simple_le_iff]
      have h1 : (s - algebraMap ℚ K a)⁻¹ ∈ ℚ⟮(s - algebraMap ℚ K a)⁻¹⟯ := mem_adjoin_simple_self ℚ _
      have h2 := add_mem (inv_mem h1) (IntermediateField.algebraMap_mem ℚ⟮(s - algebraMap ℚ K a)⁻¹⟯ a)
      rwa [inv_inv, sub_add_cancel] at h2
    have hw0 : s - algebraMap ℚ K a ≠ 0 := by
      intro h0
      exact hst (by rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap a)
    let _ : Invertible (s - algebraMap ℚ K a) := invertibleOfNonzero hw0
    have hcomp : (p.comp (X + C a)).natDegree ≤ m := by
      rw [natDegree_comp, natDegree_X_add_C, mul_one]; exact hpr
    have hx₂ : aeval (s - algebraMap ℚ K a)⁻¹ (reflect m (p.comp (X + C a))) = x := by
      have h1 := eval₂_reflect_mul_pow (algebraMap ℚ K) (s - algebraMap ℚ K a) m (p.comp (X + C a)) hcomp
      rw [invOf_eq_inv, ← aeval_def, ← aeval_def, aeval_comp, map_add, aeval_X, aeval_C, sub_add_cancel,
        ← hxa] at h1
      exact mul_right_cancel₀ (pow_ne_zero _ hw0) h1
    have hmn : m ≤ n := by omega
    refine w174136 hm hP w795580 htop w430824.2.2.1 (w430824.2.2.2.1.trans (by omega)) w341143 hx₂
      (natDegree_reflect_le.trans (max_le hmn (hcomp.trans hmn))) w360284 hN2

end w387988.w530595

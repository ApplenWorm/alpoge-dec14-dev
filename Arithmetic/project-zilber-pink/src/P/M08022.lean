import Mathlib
import P.M33870
import P.M96595
import P.M51919
import P.M98769
import P.M98714
import P.M57215
import P.M45720
import P.M92301
import P.M49829
import P.M20016
import P.M39092

namespace v648205

namespace w507089

namespace w836705

namespace v502187

open NumberField NumberField.InfinitePlace w413431 IsDedekindDomain
open scoped Pointwise

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma w413905 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) : Q ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField M)

private noncomputable def w082701 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) : HeightOneSpectrum (𝓞 M) :=
  ⟨Q, hQ.isPrime, w413905 Q hQ⟩

private lemma w696002 (v : HeightOneSpectrum (𝓞 M)) (x : Mˣ)
    (hx : x ∈ w186004 M v.asIdeal 0) : v.valuationOfNeZero x = 1 := by
  have := v.isPrime
  rw [w306059] at hx
  obtain ⟨a, b, ha, hb, he, -⟩ := hx
  rw [← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq, WithZero.coe_one]
  have h1 : v.valuation M (algebraMap (𝓞 M) M a) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem _).2 ha
  have h2 : v.valuation M (algebraMap (𝓞 M) M b) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem _).2 hb
  have h3 := congrArg (v.valuation M) he
  rw [map_mul] at h3
  change _ * v.valuation M (algebraMap (𝓞 M) M b) = v.valuation M (algebraMap (𝓞 M) M a) at h3
  rw [h1, h2, mul_one] at h3
  exact h3

private lemma w176659 (x : Mˣ)
    (h : ∀ v : HeightOneSpectrum (𝓞 M), v.valuationOfNeZero x = 1) : x ∈ w535017 M := by
  have w573381 : ∀ v : HeightOneSpectrum (𝓞 M), v.valuation M (x : M) = 1 := fun v => by
    rw [← HeightOneSpectrum.valuationOfNeZero_eq, h v, WithZero.coe_one]
  have hv' : ∀ v : HeightOneSpectrum (𝓞 M), v.valuation M ((x⁻¹ : Mˣ) : M) = 1 := fun v => by
    rw [← HeightOneSpectrum.valuationOfNeZero_eq, map_inv, h v, inv_one, WithZero.coe_one]
  obtain ⟨a, ha⟩ :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one M (x : M) fun v => (w573381 v).le
  obtain ⟨b, hb⟩ :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one M ((x⁻¹ : Mˣ) : M) fun v => (hv' v).le
  have hab : a * b = 1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 M) M
    rw [map_mul, ha, hb, map_one, Units.mul_inv]
  refine ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ?_⟩
  ext
  exact ha

private lemma w645352 (v : HeightOneSpectrum (𝓞 M)) (x : Mˣ) (hx : x ∈ w535017 M) :
    v.valuationOfNeZero x = 1 := by
  obtain ⟨u, rfl⟩ := hx
  exact HeightOneSpectrum.valuation_of_unit_eq v u

omit [NumberField K] [IsGalois K M] in
private lemma w452016 (σ : Gal(M/K)) (v w : HeightOneSpectrum (𝓞 M))
    (hw : w.asIdeal = σ • v.asIdeal) (r : 𝓞 M) :
    w.intValuation (σ • r) = v.intValuation r := by
  by_cases hr : r = 0
  · subst hr; simp
  have hr' : σ • r ≠ 0 := (smul_eq_zero_iff_eq σ).not.mpr hr
  have key : ∀ n : ℕ, w.intValuation (σ • r) ≤ WithZero.exp (-(n : ℤ)) ↔
      v.intValuation r ≤ WithZero.exp (-(n : ℤ)) := by
    intro n
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem, HeightOneSpectrum.intValuation_le_pow_iff_mem,
      hw, ← smul_pow', Ideal.smul_mem_pointwise_smul_iff]
  rw [w.intValuation_eq_exp_neg_multiplicity hr', v.intValuation_eq_exp_neg_multiplicity hr] at key ⊢
  have h1 := (key (multiplicity v.asIdeal (Ideal.span {r}))).2 le_rfl
  have h2 := (key (multiplicity w.asIdeal (Ideal.span {σ • r}))).1 le_rfl
  rw [WithZero.exp_le_exp] at h1 h2
  rw [le_antisymm h1 h2]

omit [NumberField K] [IsGalois K M] in
private lemma v210575 (σ : Gal(M/K)) (v w : HeightOneSpectrum (𝓞 M))
    (hw : w.asIdeal = σ • v.asIdeal) (x : Mˣ) :
    w.valuationOfNeZero (w552129 K M σ x) = v.valuationOfNeZero x := by
  rw [← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq,
    HeightOneSpectrum.valuationOfNeZero_eq]
  obtain ⟨a, b, -, he⟩ := IsFractionRing.div_surjective (𝓞 M) (x : M)
  have hσ : ((w552129 K M σ x : Mˣ) : M) =
      algebraMap (𝓞 M) M (σ • a) / algebraMap (𝓞 M) M (σ • b) := by
    change σ (x : M) = _
    rw [← he, map_div₀]
    rfl
  rw [hσ, ← he, map_div₀, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, w452016 σ v w hw a, w452016 σ v w hw b]

private lemma w783643 {X : Type*} [Fintype X] [DecidableEq X]
    (R : AddSubgroup (X → ℤ)) (c : X → ℤ) (hc : ∀ x, c x ≠ 0)
    (hR : ∀ x, (Pi.single x (c x) : X → ℤ) ∈ R) : R.FiniteIndex := by
  set N : ℤ := ∏ x, c x with hN
  have w595136 : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => hc x
  have hmem : ∀ f : X → ℤ, (fun x => N * f x) ∈ R := by
    intro f
    have he : (fun x => N * f x) = ∑ x, (Pi.single x (N * f x) : X → ℤ) := by
      ext y
      simp [Finset.sum_apply, Pi.single_apply]
    rw [he]
    refine AddSubgroup.sum_mem _ fun x _ => ?_
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem c (Finset.mem_univ x)
    have hs : (Pi.single x (N * f x) : X → ℤ) = (k * f x) • (Pi.single x (c x) : X → ℤ) := by
      rw [hN, hk]
      ext y
      by_cases hy : y = x
      · subst hy; simp; ring
      · simp [Pi.single_apply, hy]
    rw [hs]
    exact AddSubgroup.zsmul_mem _ (hR x) _
  have hsurj : Function.Surjective
      (fun g : X → Fin N.natAbs => (QuotientAddGroup.mk (fun x => ((g x : ℕ) : ℤ)) :
        (X → ℤ) ⧸ R)) := by
    intro q
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine ⟨fun x => ⟨(f x % N).toNat, ?_⟩, ?_⟩
    · have h1 := Int.emod_nonneg (f x) w595136
      have h2 := Int.emod_lt (f x) w595136
      omega
    · rw [QuotientAddGroup.eq]
      have he : -(fun x => (((f x % N).toNat : ℕ) : ℤ)) + f = fun x => N * (f x / N) := by
        ext x
        have h1 := Int.emod_nonneg (f x) w595136
        have h2 := Int.emod_def (f x) N
        simp only [Pi.add_apply, Pi.neg_apply, Int.toNat_of_nonneg h1]
        linarith
      rw [he]
      exact hmem _
  have : Finite ((X → ℤ) ⧸ R) := Finite.of_surjective _ hsurj
  exact AddSubgroup.finiteIndex_of_finite_quotient

private lemma w081592 {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (σA : AddMonoid.End A) (w843171 : AddMonoid.End B) (n : ℕ) (e : A ≃+ B)
    (he : ∀ a, e (σA a) = w843171 (e a)) :
    (w878995 σA n ↔ w878995 w843171 n) ∧ w020314 σA n = w020314 w843171 n := by
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := w130122 σA w843171 n e he
  refine ⟨⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩, ?_⟩
  · have := h.1; exact Finite.of_equiv _ e0.toEquiv
  · have := h.2; exact Finite.of_equiv _ e1.toEquiv
  · have := h.1; exact Finite.of_equiv _ e0.toEquiv.symm
  · have := h.2; exact Finite.of_equiv _ e1.toEquiv.symm
  · unfold w020314
    rw [Nat.card_congr e0.toEquiv, Nat.card_congr e1.toEquiv]

private lemma w211147 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) :
    ∃ a : 𝓞 M, a ≠ 0 ∧ a ∈ Q ∧ ∀ Q' : Ideal (𝓞 M), Q'.IsPrime → Q' ≠ Q → a ∉ Q' := by
  have w307765 : Q ∈ nonZeroDivisors (Ideal (𝓞 M)) := mem_nonZeroDivisors_of_ne_zero (w413905 Q hQ)
  obtain ⟨k, hk, w462571⟩ := (isOfFinOrder_of_finite (ClassGroup.mk0 ⟨Q, w307765⟩)).exists_pow_eq_one
  have w305288 : Q ^ k ≠ ⊥ := pow_ne_zero k (w413905 Q hQ)
  have w817123 : Q ^ k ∈ nonZeroDivisors (Ideal (𝓞 M)) := mem_nonZeroDivisors_of_ne_zero w305288
  have w513829 : (⟨Q ^ k, w817123⟩ : nonZeroDivisors (Ideal (𝓞 M))) = ⟨Q, w307765⟩ ^ k :=
    Subtype.ext (by simp)
  have w062960 : ClassGroup.mk0 (⟨Q ^ k, w817123⟩ : nonZeroDivisors (Ideal (𝓞 M))) = 1 := by
    rw [w513829, map_pow, w462571]
  obtain ⟨a, ha⟩ := ((ClassGroup.mk0_eq_one_iff w817123).1 w062960).principal
  have ha' : Q ^ k = Ideal.span {a} := ha
  refine ⟨a, ?_, ?_, ?_⟩
  · rintro rfl
    apply w305288
    rw [ha', Ideal.span_singleton_eq_bot]
  · have : a ∈ Q ^ k := by rw [ha']; exact Ideal.mem_span_singleton_self a
    exact Ideal.pow_le_self hk.ne' this
  · intro Q' hQ' w713276 hmem
    have hle : Q ^ k ≤ Q' := by rw [ha', Ideal.span_le, Set.singleton_subset_iff]; exact hmem
    exact w713276 (hQ.eq_of_le hQ'.ne_top (hQ'.le_of_pow_le hle)).symm

private abbrev w761642 (K M : Type) [Field K] [Field M] [NumberField M] [Algebra K M]
    (S : Finset (Ideal (𝓞 K))) : Type :=
  {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) ∈ S}

omit [NumberField K] [NumberField M] [IsGalois K M] in
private lemma w008983 (σ : Gal(M/K)) (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) :
    (σ • Q).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective _)

private lemma w846220 (σ : Gal(M/K)) (Q : Ideal (𝓞 M)) :
    (σ • Q).under (𝓞 K) = Q.under (𝓞 K) := by
  ext r
  rw [Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_algebraMap]

omit [NumberField K] [IsGalois K M] in
private lemma w437352 (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    Finite (w761642 K M S) := by
  have hsub : {Q : Ideal (𝓞 M) | Q.IsMaximal ∧ Q.under (𝓞 K) ∈ S} ⊆
      ⋃ p ∈ (S : Set (Ideal (𝓞 K))), p.primesOver (𝓞 M) := by
    rintro Q ⟨hQ, w403273⟩
    exact Set.mem_biUnion (x := Q.under (𝓞 K)) w403273 ⟨hQ.isPrime, ⟨rfl⟩⟩
  have hfin : (⋃ p ∈ (S : Set (Ideal (𝓞 K))), p.primesOver (𝓞 M)).Finite :=
    S.finite_toSet.biUnion fun p hp => by
      have := hS p hp
      exact IsDedekindDomain.primesOver_finite p (𝓞 M)
  exact (hfin.subset hsub).to_subtype

private lemma w681590 (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    w308719 K M p ∣ Module.finrank K M := by
  have w181343 : {Q : Ideal (𝓞 M) | Q.IsMaximal ∧ Q.under (𝓞 K) = p} = p.primesOver (𝓞 M) := by
    ext Q
    constructor
    · rintro ⟨hQ, hQp⟩
      exact ⟨hQ.isPrime, ⟨hQp.symm⟩⟩
    · rintro ⟨hQ, hl⟩
      exact ⟨Ideal.IsMaximal.of_liesOver_isMaximal Q p, hl.over.symm⟩
  have hnum : w308719 K M p = (p.primesOver (𝓞 M)).ncard := by
    rw [w308719, ← w181343, ← Nat.card_coe_set_eq]
    rfl
  rw [hnum, ← IsGalois.card_aut_eq_finrank,
    ← Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p (𝓞 M) Gal(M/K)]
  exact Dvd.intro _ rfl

private noncomputable def w624007 (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K)) :
    Equiv.Perm (w761642 K M S) where
  toFun Q := ⟨σ⁻¹ • Q.1, w008983 σ⁻¹ Q.1 Q.2.1, by rw [w846220]; exact Q.2.2⟩
  invFun Q := ⟨σ • Q.1, w008983 σ Q.1 Q.2.1, by rw [w846220]; exact Q.2.2⟩
  left_inv Q := Subtype.ext (smul_inv_smul σ Q.1)
  right_inv Q := Subtype.ext (inv_smul_smul σ Q.1)

private lemma w323451 (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K)) (i : ℕ) (Q : w761642 K M S) :
    ((w624007 S σ ^ i) Q).1 = (σ⁻¹ ^ i) • Q.1 := by
  induction i generalizing Q with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ, mul_smul]
    rfl

theorem w632066 (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ p ∈ S, p.IsMaximal) :
    w878995 (w901374 (w552129 K M σ) (w891744 K M S) (w535017 M) (w965983 S σ)
        (w758583 σ)) (Module.finrank K M) ∧
      w020314 (w901374 (w552129 K M σ) (w891744 K M S) (w535017 M) (w965983 S σ)
        (w758583 σ)) (Module.finrank K M) =
        ((∏ p ∈ S, Module.finrank K M / w308719 K M p : ℕ) : ℚ) := by
  classical
  have hn : 0 < Module.finrank K M := Module.finrank_pos
  have : Finite (w761642 K M S) := w437352 S hS
  have : Fintype (w761642 K M S) := Fintype.ofFinite _
  have w441061 : ∀ Q : w761642 K M S, (w535017 M).subgroupOf (w891744 K M S) ≤
      ((w082701 Q.1 Q.2.1).valuationOfNeZero.comp (w891744 K M S).subtype).ker := by
    intro Q x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    exact w645352 _ _ (Subgroup.mem_subgroupOf.1 hx)
  let L : w761642 K M S → (w891744 K M S ⧸ (w535017 M).subgroupOf (w891744 K M S) →*
      Multiplicative ℤ) := fun Q => QuotientGroup.lift _ _ (w441061 Q)
  let F : Additive (w891744 K M S ⧸ (w535017 M).subgroupOf (w891744 K M S)) →+
      (w761642 K M S → ℤ) :=
    { toFun := fun q Q => Multiplicative.toAdd (L Q (Additive.toMul q))
      map_zero' := by funext Q; simp
      map_add' := by intro a b; funext Q; simp [toMul_add] }
  have w426507 : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul q)
    have hq' : q = Additive.ofMul (QuotientGroup.mk y) := by rw [hy]; rfl
    subst hq'
    rw [← ofMul_one]
    congr 1
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    apply w176659
    intro v
    by_cases w651042 : v.asIdeal.under (𝓞 K) ∈ S
    · have h0 := congrFun hq ⟨v.asIdeal, v.isMaximal, w651042⟩
      exact toAdd_eq_zero.1 h0
    · have hy2 := y.2
      simp only [w891744, Subgroup.mem_iInf] at hy2
      exact w696002 v _ (hy2 v.asIdeal ⟨v.isMaximal, w651042⟩)
  have hequiv : ∀ q, F (w901374 (w552129 K M σ) (w891744 K M S) (w535017 M)
      (w965983 S σ) (w758583 σ) q) = w177461 (w624007 S σ) (F q) := by
    intro q
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul q)
    have hq' : q = Additive.ofMul (QuotientGroup.mk y) := by rw [hy]; rfl
    subst hq'
    funext Q
    exact congrArg Multiplicative.toAdd (v210575 σ (w082701 (σ⁻¹ • Q.1) (w008983 σ⁻¹ Q.1 Q.2.1))
      (w082701 Q.1 Q.2.1) (smul_inv_smul σ Q.1).symm (y : Mˣ))
  have hR : ∀ f ∈ F.range, w177461 (w624007 S σ) f ∈ F.range := by
    rintro _ ⟨q, rfl⟩
    exact ⟨_, hequiv q⟩
  let e := AddMonoidHom.ofInjective w426507
  have he : ∀ a, e (w901374 (w552129 K M σ) (w891744 K M S) (w535017 M)
      (w965983 S σ) (w758583 σ) a) =
        w095299 (w177461 (w624007 S σ)) F.range hR (e a) := fun a =>
    Subtype.ext (hequiv a)
  have hfi : F.range.FiniteIndex := by
    choose a ha0 w468052 w729994 using fun Q : w761642 K M S => w211147 Q.1 Q.2.1
    have w713276 : ∀ Q, algebraMap (𝓞 M) M (a Q) ≠ 0 := fun Q =>
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 M) M)).2 (ha0 Q)
    let u : w761642 K M S → Mˣ := fun Q => Units.mk0 _ (w713276 Q)
    have w573277 : ∀ (Q : w761642 K M S) (v : HeightOneSpectrum (𝓞 M)), v.asIdeal ≠ Q.1 →
        v.valuationOfNeZero (u Q) = 1 := by
      intro Q v w573381
      rw [← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq, Units.val_mk0,
        WithZero.coe_one]
      exact (HeightOneSpectrum.valuation_eq_one_iff_notMem _).2 (w729994 Q v.asIdeal v.isPrime w573381)
    have w356534 : ∀ Q : w761642 K M S, (w082701 Q.1 Q.2.1).valuationOfNeZero (u Q) ≠ 1 := by
      intro Q h
      have h' := congrArg (fun t : Multiplicative ℤ => (t : WithZero (Multiplicative ℤ))) h
      simp only [HeightOneSpectrum.valuationOfNeZero_eq, Units.val_mk0, WithZero.coe_one, u] at h'
      have hlt : (w082701 Q.1 Q.2.1).valuation M (algebraMap (𝓞 M) M (a Q)) < 1 :=
        (HeightOneSpectrum.valuation_lt_one_iff_mem _ _).2 (w468052 Q)
      rw [h'] at hlt
      exact lt_irrefl _ hlt
    have w044945 : ∀ Q, u Q ∈ w891744 K M S := by
      intro Q
      simp only [w891744, Subgroup.mem_iInf]
      rintro Q' ⟨w369679, w675936⟩
      have hne' : Q' ≠ Q.1 := fun h => w675936 (h ▸ Q.2.2)
      exact Subgroup.subset_closure ⟨a Q, 1, w729994 Q Q' w369679.isPrime hne',
        (Ideal.ne_top_iff_one _).1 w369679.ne_top, by simp [u], by simp⟩
    let c : w761642 K M S → ℤ := fun Q =>
      Multiplicative.toAdd ((w082701 Q.1 Q.2.1).valuationOfNeZero (u Q))
    refine w783643 F.range c (fun Q h => w356534 Q (toAdd_eq_zero.1 h)) fun Q => ?_
    refine ⟨Additive.ofMul (QuotientGroup.mk ⟨u Q, w044945 Q⟩), ?_⟩
    funext Q'
    by_cases h : Q' = Q
    · subst h
      rw [Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne h]
      exact toAdd_eq_zero.2 (w573277 Q (w082701 Q'.1 Q'.2.1) fun e => h (Subtype.ext e))
  let c' : w761642 K M S → S := fun Q => ⟨Q.1.under (𝓞 K), Q.2.2⟩
  have hc' : ∀ Q, c' (w624007 S σ Q) = c' Q := fun Q => Subtype.ext (w846220 σ⁻¹ Q.1)
  have w428071 : w624007 S σ ^ Module.finrank K M = 1 := by
    have w203449 : σ ^ Module.finrank K M = 1 := by
      rw [← IsGalois.card_aut_eq_finrank]
      exact pow_card_eq_one'
    ext Q
    rw [w323451, inv_pow, w203449, inv_one, one_smul]
    rfl
  have hsurj : Function.Surjective c' := by
    intro p
    have := hS p.1 p.2
    obtain ⟨P, w022361, hPl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) p.1
    exact ⟨⟨P, w022361, by rw [← hPl.over]; exact p.2⟩, Subtype.ext hPl.over.symm⟩
  have w208364 : ∀ Q Q', c' Q = c' Q' → ∃ i : ℕ, (w624007 S σ ^ i) Q = Q' := by
    intro Q Q' hQQ'
    have hu : Q.1.under (𝓞 K) = Q'.1.under (𝓞 K) := congrArg Subtype.val hQQ'
    have := Q.2.1.isPrime
    have := Q'.2.1.isPrime
    have : Q.1.LiesOver (Q.1.under (𝓞 K)) := ⟨rfl⟩
    have : Q'.1.LiesOver (Q.1.under (𝓞 K)) := ⟨hu⟩
    obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Q.1.under (𝓞 K)) Q.1 Q'.1 Gal(M/K)
    have w445545 : τ ∈ Subgroup.zpowers σ⁻¹ := by rw [Subgroup.zpowers_inv]; exact hσ τ
    obtain ⟨i, hi⟩ := (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 w445545)
    exact ⟨i, Subtype.ext (by rw [w323451, hi, hτ])⟩
  have w423081 : ∀ p : S, Nat.card {Q : w761642 K M S // c' Q = p} = w308719 K M p.1 := by
    intro p
    rw [w308719]
    exact Nat.card_congr
      { toFun := fun Q => ⟨Q.1.1, Q.1.2.1, congrArg Subtype.val Q.2⟩
        invFun := fun Q => ⟨⟨Q.1, Q.2.1, by rw [Q.2.2]; exact p.2⟩, Subtype.ext Q.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  obtain ⟨w710898, w710256, w022775⟩ := w668869 (w624007 S σ) (Module.finrank K M) hn w428071 c' hc'
    hsurj w208364
  have w294412 := w237291 (w177461 (w624007 S σ)) (Module.finrank K M) w710898 F.range
    (w095299 (w177461 (w624007 S σ)) F.range hR) (fun _ => rfl)
  have hcong := w081592 _ _ (Module.finrank K M) e he
  refine ⟨hcong.1.2 (w294412.1.2 w710256), ?_⟩
  rw [hcong.2, w294412.2, w022775, Nat.cast_prod, ← Finset.prod_coe_sort S]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hp := hS p.1 p.2
  rw [w423081 p, Nat.cast_div (w681590 p.1 hp)]
  exact_mod_cast (Nat.pos_of_ne_zero (by have := (w197643 (M := M) p.1 hp).1; omega)).ne'

end v502187

end w836705

end w507089

end v648205

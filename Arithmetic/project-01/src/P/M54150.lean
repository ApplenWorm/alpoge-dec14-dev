import Mathlib
import P.M24674

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

namespace w733392.E.w512765

open MvPolynomial

theorem w090164 {R S M : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]
    [Algebra.IsIntegral R S] [Field M] [IsAlgClosed M]
    (hinj : Function.Injective (algebraMap R S)) (φ : R →+* M) :
    ∃ ev : S →+* M, ∀ r, ev (algebraMap R S r) = φ r := by
  classical
  set p := RingHom.ker φ with hp
  haveI : p.IsPrime := RingHom.ker_isPrime φ
  obtain ⟨Q, -, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal S) (by
    intro r hr
    rw [Ideal.mem_comap, Ideal.mem_bot, ← map_zero (algebraMap R S)] at hr
    rw [hinj hr]; exact p.zero_mem)
  haveI := hQ
  haveI : Q.LiesOver p := ⟨hQp.symm⟩
  letI : Algebra (R ⧸ p) M := (RingHom.kerLift φ).toAlgebra
  haveI : FaithfulSMul (R ⧸ p) M :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective φ)
  haveI : Module.IsTorsionFree (R ⧸ p) M := FaithfulSMul.to_isTorsionFree _ _
  haveI : Module.IsTorsionFree (R ⧸ p) (S ⧸ Q) := FaithfulSMul.to_isTorsionFree _ _
  haveI : Algebra.IsAlgebraic (R ⧸ p) (S ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let f : (S ⧸ Q) →ₐ[R ⧸ p] M := IsAlgClosed.lift
  refine ⟨f.toRingHom.comp (Ideal.Quotient.mk Q), fun r => ?_⟩
  have h1 : Ideal.Quotient.mk Q (algebraMap R S r) =
      algebraMap (R ⧸ p) (S ⧸ Q) (Ideal.Quotient.mk p r) :=
    rfl
  rw [RingHom.comp_apply, h1]
  change f (algebraMap (R ⧸ p) (S ⧸ Q) _) = _
  rw [AlgHom.commutes]
  exact RingHom.kerLift_mk φ r

theorem w953751 {R Ω M : Type*} [CommRing R] [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]
    [Field M] (ev : integralClosure R Ω →+* M) (q : Polynomial (integralClosure R Ω))
    (hq : IsUnit q.leadingCoeff) (t : M) (ht : (q.map ev).eval t = 0) :
    ∃ r, q.eval r = 0 ∧ ev r = t := by
  classical
  set w905155 := q.map (algebraMap (integralClosure R Ω) Ω) with w480260
  have w749051 : w905155.Splits := IsAlgClosed.splits w905155
  obtain ⟨u, hu⟩ := hq
  have w295639 : (Polynomial.C (↑u⁻¹ : integralClosure R Ω) * q).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, ← hu]
    exact u.inv_mul
  have hmem : ∀ r ∈ w905155.roots, r ∈ integralClosure R Ω := by
    intro r hr
    have hr0 : Polynomial.eval₂ (algebraMap (integralClosure R Ω) Ω) r (Polynomial.C (↑u⁻¹ : integralClosure R Ω) * q) = 0 := by
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      have : Polynomial.eval₂ (algebraMap (integralClosure R Ω) Ω) r q = 0 := by
        rw [← Polynomial.eval_map]; exact (Polynomial.mem_roots'.1 hr).2
      rw [this, mul_zero]
    have hint : IsIntegral (integralClosure R Ω) r := ⟨_, w295639, hr0⟩
    exact (mem_integralClosure_iff R Ω).2 (isIntegral_trans (R := R) r hint)
  let w398963 : Multiset (integralClosure R Ω) := w905155.roots.attach.map fun r => ⟨r.1, hmem r.1 r.2⟩
  have hrs : w398963.map (algebraMap (integralClosure R Ω) Ω) = w905155.roots := by
    simp only [w398963, Multiset.map_map]
    conv_rhs => rw [← Multiset.attach_map_val w905155.roots]
    rfl
  have hfac : q = Polynomial.C q.leadingCoeff * (w398963.map fun s => Polynomial.X - Polynomial.C s).prod := by
    apply Polynomial.map_injective (algebraMap (integralClosure R Ω) Ω) Subtype.val_injective
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
    have hlc : algebraMap (integralClosure R Ω) Ω q.leadingCoeff = w905155.leadingCoeff := by
      rw [w480260, Polynomial.leadingCoeff_map_of_injective Subtype.val_injective]
    rw [hlc]
    conv_lhs => rw [← w480260, w749051.eq_prod_roots]
    congr 2
    rw [← hrs, Multiset.map_map]
    congr 1
    funext s
    simp
  have w000881 : (q.map ev).eval t = ev q.leadingCoeff * (w398963.map fun s => t - ev s).prod := by
    conv_lhs => rw [hfac]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl (fun s _ => by simp)
  rw [w000881] at ht
  have w713276 : ev q.leadingCoeff ≠ 0 := by
    rw [← hu]; exact (u.isUnit.map ev).ne_zero
  have w728137 : (w398963.map fun s => t - ev s).prod = 0 := (mul_eq_zero.1 ht).resolve_left w713276
  obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 w728137)
  refine ⟨y, ?_, (sub_eq_zero.1 hy0).symm⟩
  have hyr : algebraMap (integralClosure R Ω) Ω y ∈ w905155.roots := by
    rw [← hrs]; exact Multiset.mem_map_of_mem _ hy
  have h2 := (Polynomial.mem_roots'.1 hyr).2
  rw [w480260, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_hom] at h2
  exact Subtype.val_injective (by simpa using h2)

section w055914
variable {n : ℕ} {A : Type*} [CommRing A]

noncomputable def w317477 (j : Fin n) (g : Fin n → A) (m : MvPolynomial (Fin n) ℤ) : Polynomial A :=
  aeval (fun i => if i = j then Polynomial.X else Polynomial.C (g i)) m

theorem w331177 {B : Type*} [CommRing B] (j : Fin n) (g : Fin n → A)
    (m : MvPolynomial (Fin n) ℤ) (ψ : A →+* B) (t : B) :
    ((w317477 j g m).map ψ).eval t = aeval (fun i => if i = j then t else ψ (g i)) m := by
  rw [Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom]
  have key := DFunLike.congr_fun (MvPolynomial.comp_aeval
    (f := fun i => if i = j then Polynomial.X else Polynomial.C (g i))
    (Polynomial.eval₂RingHom ψ t).toIntAlgHom) m
  rw [AlgHom.comp_apply] at key
  change (Polynomial.eval₂RingHom ψ t).toIntAlgHom (w317477 j g m) = _
  unfold w317477
  refine key.trans (congrArg (fun f => (aeval f) m) (funext fun i => ?_))
  split_ifs <;> simp

theorem w477710 (j : Fin n) (g : Fin n → A) (m : MvPolynomial (Fin n) ℤ) (t : A) :
    (w317477 j g m).eval t = aeval (Function.update g j t) m := by
  have h := w331177 j g m (RingHom.id A) t
  rw [Polynomial.map_id] at h
  rw [h]
  refine congrArg (fun f => (aeval f) m) (funext fun i => ?_)
  by_cases hi : i = j <;> simp [hi]

theorem w259358 (j : Fin n) (g : Fin n → A) (d : Fin n →₀ ℕ) :
    ∃ a : A, aeval (fun i => if i = j then Polynomial.X else Polynomial.C (g i))
      (monomial d (1 : ℤ)) = Polynomial.C a * Polynomial.X ^ (d j) := by
  refine Finsupp.induction d ⟨1, by simp⟩ ?_
  intro i k d _ _ ih
  obtain ⟨a, ha⟩ := ih
  rw [← one_mul (1 : ℤ), ← monomial_mul, map_mul, ha, aeval_monomial]
  by_cases hij : i = j
  · subst hij
    refine ⟨a, ?_⟩
    simp [pow_add]
    ring
  · refine ⟨g i ^ k * a, ?_⟩
    simp [hij, Finsupp.single_eq_of_ne, Ne.symm hij]
    ring

theorem w312181 (j : Fin n) (D : ℕ) (d : Fin n →₀ ℕ) (hj : D ≤ d j)
    (hs : (d.sum fun _ e => e) ≤ D) : d = Finsupp.single j D := by
  classical
  have hsum : (d.sum fun _ e => e) = ∑ i, d i := by
    rw [← Finsupp.degree_eq_sum]; rfl
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hs
  have h0 : ∑ i ∈ Finset.univ.erase j, d i = 0 := by omega
  rw [Finset.sum_eq_zero_iff] at h0
  ext i
  by_cases hi : i = j
  · subst hi; simp; omega
  · simp only [Finsupp.single_apply, Ne.symm hi, if_false]
    exact h0 i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)

theorem w124960 (j : Fin n) (m : MvPolynomial (Fin n) ℤ) (d : Fin n →₀ ℕ)
    (hd : d ∈ m.support) : d j ≤ m.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree hd)
  have hsum : (d.sum fun _ e => e) = ∑ i, d i := by
    rw [← Finsupp.degree_eq_sum]; rfl
  rw [hsum]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)

theorem w995281 (j : Fin n) (g : Fin n → A) (m : MvPolynomial (Fin n) ℤ) :
    (w317477 j g m).coeff m.totalDegree =
      ((m.coeff (Finsupp.single j m.totalDegree) : ℤ) : A) ∧
    ∀ k, m.totalDegree < k → (w317477 j g m).coeff k = 0 := by
  classical
  choose a ha using w259358 j g (A := A)
  have hsum : w317477 j g m = ∑ d ∈ m.support,
      (m.coeff d) • (Polynomial.C (a d) * Polynomial.X ^ (d j)) := by
    unfold w317477
    conv_lhs => rw [m.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← ha d, ← map_zsmul, smul_monomial, smul_eq_mul, mul_one]
  have w313712 : a (Finsupp.single j m.totalDegree) = 1 := by
    have h := ha (Finsupp.single j m.totalDegree)
    rw [aeval_monomial, Finsupp.prod_single_index (by simp)] at h
    simp only [if_true, map_one, one_mul, Finsupp.single_eq_same] at h
    have h2 := congrArg (fun p => Polynomial.coeff p m.totalDegree) h
    simpa using h2.symm
  constructor
  · rw [hsum, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single (Finsupp.single j m.totalDegree)]
    · rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow, Finsupp.single_eq_same, if_pos rfl,
        w313712, zsmul_eq_mul, mul_one]
    · intro d hd w713276
      rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow]
      split_ifs with h
      · exact absurd (w312181 j _ d h.le (le_totalDegree hd)) w713276
      · exact smul_zero _
    · intro h
      simp [MvPolynomial.notMem_support_iff.1 h]
  · intro k hk
    rw [hsum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow, if_neg, smul_zero]
    have := w124960 j m d hd
    omega

end w055914

section Integral

theorem w967822 {B : Type*} [CommRing B] (f g : Fin 10 → B) (p : MvPolynomial (Fin 10) ℤ)
    (h : ∀ i ∈ p.vars, f i = g i) : aeval f p = aeval g p := by
  rw [aeval_eq_eval₂Hom, aeval_eq_eval₂Hom]
  exact eval₂Hom_congr' rfl (fun i hi _ => h i hi) rfl

theorem w104209 {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (g : Fin 10 → A)
    (p : MvPolynomial (Fin 10) ℤ) : φ (aeval g p) = aeval (fun i => φ (g i)) p := by
  have key := DFunLike.congr_fun (MvPolynomial.comp_aeval (f := g) φ.toIntAlgHom) p
  rw [AlgHom.comp_apply] at key
  exact key

theorem w595267 {j i : Fin 10} {p : MvPolynomial (Fin 10) ℤ} (w573381 : p.vars ⊆ w733392.E.v746011 j)
    (hi : i ∈ p.vars) (w713276 : i ≠ j) : i.val < j.val := by
  have h := w573381 hi
  simp only [w733392.E.v746011, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact lt_of_le_of_ne (Fin.le_iff_val_le_val.1 h) (fun e => w713276 (Fin.ext e))

theorem w130445 {Q A : Type*} [CommRing Q] [Algebra ℚ Q] [CommRing A] [Algebra Q A]
    (c : ℤ) (hc : c ≠ 0) : IsUnit ((c : A)) := by
  have h : ((c : ℚ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 hc
  have e : (c : A) = algebraMap Q A (algebraMap ℚ Q (c : ℚ)) := by
    rw [map_intCast, map_intCast]
  rw [e]
  exact ((isUnit_iff_ne_zero.2 h).map _).map _

theorem w066014 {j i : Fin 10} {p : MvPolynomial (Fin 10) ℤ} (w573381 : p.vars ⊆ w733392.E.v746011 j)
    (hi : i ∈ p.vars) : i.val ≤ j.val := by
  have h := w573381 hi
  simp only [w733392.E.v746011, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact Fin.le_iff_val_le_val.1 h

theorem w893188 {A : Type*} [CommRing A] [Nontrivial A] (j : Fin 10) (g : Fin 10 → A)
    (m : MvPolynomial (Fin 10) ℤ) (hunit : ∀ c : ℤ, c ≠ 0 → IsUnit (c : A)) (hL : w733392.E.w813283 j m) :
    (w317477 j g m).natDegree = m.totalDegree ∧ IsUnit (w317477 j g m).leadingCoeff := by
  obtain ⟨⟨-, hc⟩, -⟩ := hL
  obtain ⟨w643909, w404848⟩ := w995281 j g m
  have hu := hunit _ hc
  have w083233 : (w317477 j g m).natDegree = m.totalDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.2 w404848) (w643909 ▸ hu.ne_zero)
  refine ⟨w083233, ?_⟩
  rw [Polynomial.leadingCoeff, w083233, w643909]
  exact hu

theorem w140283 {A : Type*} [CommRing A] [Nontrivial A] [Algebra ℚ A] (j : Fin 10) (g : Fin 10 → A)
    (m : MvPolynomial (Fin 10) ℤ) (hL : w733392.E.w813283 j m) :
    (w317477 j g m).natDegree = m.totalDegree ∧ IsUnit (w317477 j g m).leadingCoeff := by
  obtain ⟨⟨-, hc⟩, -⟩ := hL
  obtain ⟨w643909, w404848⟩ := w995281 j g m
  have hu : IsUnit ((m.coeff (Finsupp.single j m.totalDegree) : ℤ) : A) :=
    w130445 (Q := ℚ) _ hc
  have w083233 : (w317477 j g m).natDegree = m.totalDegree :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.2 w404848) (w643909 ▸ hu.ne_zero)
  refine ⟨w083233, ?_⟩
  rw [Polynomial.leadingCoeff, w083233, w643909]
  exact hu

theorem w804258 {B A : Type*} [CommRing B] [CommRing A] [Algebra B A] (q : Polynomial B)
    (hq : IsUnit q.leadingCoeff) (x : A) (hx : (q.map (algebraMap B A)).eval x = 0) :
    IsIntegral B x := by
  obtain ⟨u, hu⟩ := hq
  have w295639 : (Polynomial.C (↑u⁻¹ : B) * q).Monic :=
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  exact ⟨_, w295639, by rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← Polynomial.eval_map, hx, mul_zero]⟩

theorem w708447 {w871030 : Type*} [Field w871030] [CharZero w871030] (z : ℕ) (η : Fin 10 → w871030)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hL : ∀ j : Fin 10, z ≤ j.val → w733392.E.w813283 j (m j))
    (h0 : ∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) :
    ∀ i, IsIntegral (w733392.E.w608704 z η) (η i) := by
  classical
  suffices H : ∀ k : ℕ, ∀ i : Fin 10, i.val < k → IsIntegral (w733392.E.w608704 z η) (η i) from
    fun i => H _ i (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact ih i h
    by_cases hz : i.val < z
    · have hm : η i ∈ w733392.E.w608704 z η := Algebra.subset_adjoin ⟨i, hz, rfl⟩
      exact isIntegral_algebraMap (x := (⟨η i, hm⟩ : w733392.E.w608704 z η))
    · let A := integralClosure (w733392.E.w608704 z η) w871030
      let g : Fin 10 → A := fun i' => if h' : i'.val < k then
        ⟨η i', (mem_integralClosure_iff _ w871030).2 (ih i' h')⟩ else 0
      have w467514 := hL i (by omega)
      obtain ⟨-, hlc⟩ := w140283 i g (m i) w467514
      have w432456 : ((w317477 i g (m i)).map (algebraMap A w871030)).eval (η i) = 0 := by
        rw [w331177, ← h0 i (by omega)]
        apply w967822
        intro i' hi'
        by_cases e : i' = i
        · simp [e]
        · have hlt : i'.val < k := h ▸ w595267 w467514.1.1 hi' e
          simp [e, g, hlt]
      exact isIntegral_trans (R := w733392.E.w608704 z η) _ (w804258 _ hlc _ w432456)

end Integral

section Degree

open IntermediateField in
theorem w747640 {w871030 : Type*} [Field w871030] [CharZero w871030] (z δ : ℕ) (hδ : 1 ≤ δ)
    (η : Fin 10 → w871030) (m : Fin 10 → MvPolynomial (Fin 10) ℤ)
    (htop : IntermediateField.adjoin ℚ (Set.range η) = ⊤)
    (hL : ∀ j : Fin 10, z ≤ j.val → w733392.E.w813283 j (m j))
    (hD : ∀ j : Fin 10, z ≤ j.val → (m j).totalDegree ≤ δ)
    (h0 : ∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) :
    FiniteDimensional (w733392.E.w215002 z η) w871030 ∧ Module.finrank (w733392.E.w215002 z η) w871030 ≤ δ ^ 10 := by
  classical
  let F : ℕ → IntermediateField ℚ w871030 := fun k => adjoin ℚ (η '' {i : Fin 10 | i.val < k})
  have hmono : ∀ a b, a ≤ b → F a ≤ F b := fun a b hab =>
    adjoin.mono ℚ _ _ (Set.image_mono fun i (hi : i.val < a) => (lt_of_lt_of_le hi hab : i.val < b))
  have hz : w733392.E.w215002 z η = F z := rfl
  have step : ∀ k, z ≤ k → (hk : k < 10) →
      0 < relfinrank (F k) (F (k + 1)) ∧ relfinrank (F k) (F (k + 1)) ≤ δ := by
    intro k w579332 hk
    let j : Fin 10 := ⟨k, hk⟩
    have hle : F k ≤ adjoin ℚ (η '' {i : Fin 10 | i.val < k + 1}) := hmono k (k + 1) (Nat.le_succ k)
    have w855606 : extendScalars hle = adjoin (F k) {η j} := by
      rw [extendScalars_adjoin]
      refine le_antisymm ?_ (adjoin.mono _ _ _ (Set.singleton_subset_iff.2 ⟨j, Nat.lt_succ_self k, rfl⟩))
      rw [adjoin_le_iff]
      rintro _ ⟨i, hi, rfl⟩
      by_cases e : i = j
      · rw [e]; exact subset_adjoin _ _ (Set.mem_singleton _)
      · have hik : i.val < k := by
          have : i.val ≠ k := fun h => e (Fin.ext h)
          simp only [Set.mem_ofPred_eq] at hi
          omega
        have hm : η i ∈ F k := subset_adjoin ℚ _ ⟨i, hik, rfl⟩
        exact (adjoin (F k) {η j}).algebraMap_mem (⟨η i, hm⟩ : F k)
    let g : Fin 10 → F k := fun i => if h : i.val < k then ⟨η i, subset_adjoin ℚ _ ⟨i, h, rfl⟩⟩ else 0
    have w162880 := hL j w579332
    obtain ⟨w083233, hlc⟩ := w140283 j g (m j) w162880
    have w432456 : ((w317477 j g (m j)).map (algebraMap (F k) w871030)).eval (η j) = 0 := by
      rw [w331177, ← h0 j w579332]
      apply w967822
      intro i' hi' 
      by_cases e : i' = j
      · simp [e]
      · have hlt : i'.val < k := w595267 w162880.1.1 hi' e
        simp [e, g, hlt]
    have hint : IsIntegral (F k) (η j) := w804258 _ hlc _ w432456
    have hpne : w317477 j g (m j) ≠ 0 := fun h => by
      rw [h, Polynomial.leadingCoeff_zero] at hlc; exact not_isUnit_zero hlc
    have hfr : relfinrank (F k) (F (k + 1)) = (minpoly (F k) (η j)).natDegree := by
      rw [relfinrank_eq_finrank_of_le hle, w855606, adjoin.finrank hint]
    rw [hfr]
    refine ⟨minpoly.natDegree_pos hint, ?_⟩
    have w795580 := minpoly.degree_le_of_ne_zero (F k) (η j) hpne (by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact w432456)
    have := Polynomial.natDegree_le_natDegree w795580
    rw [w083233] at this
    exact this.trans (hD j w579332)
  have hind : ∀ k, z ≤ k → k ≤ 10 →
      0 < relfinrank (F z) (F k) ∧ relfinrank (F z) (F k) ≤ δ ^ (k - z) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; rw [relfinrank_self]; simp
    | succ k w579332 ih =>
      intro w409520
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨h3, h4⟩ := step k w579332 (by omega)
      rw [← relfinrank_mul_relfinrank (hmono z k w579332) (hmono k (k + 1) (Nat.le_succ k))]
      refine ⟨Nat.mul_pos h1 h3, ?_⟩
      rw [show k + 1 - z = (k - z) + 1 by omega, pow_succ]
      exact Nat.mul_le_mul h2 h4
  by_cases w563695 : z ≤ 10
  · obtain ⟨h1, h2⟩ := hind 10 w563695 le_rfl
    have w555067 : F 10 = ⊤ := by
      rw [← htop]
      show adjoin ℚ _ = adjoin ℚ _
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, i.isLt, h⟩⟩
    rw [w555067, relfinrank_top_right, ← hz] at h1 h2
    exact ⟨Module.finite_of_finrank_pos h1, h2.trans (Nat.pow_le_pow_right hδ (by omega))⟩
  · have w240261 : w733392.E.w215002 z η = ⊤ := by
      rw [← htop]
      show adjoin ℚ _ = adjoin ℚ _
      congr 1
      ext x
      simp only [Set.mem_image, w733392.E.w009923, Set.mem_ofPred_eq, Set.mem_range]
      exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, by omega, h⟩⟩
    rw [w240261]
    have h1 : Module.finrank (⊤ : IntermediateField ℚ w871030) w871030 = 1 := IntermediateField.finrank_top
    exact ⟨Module.finite_of_finrank_pos (by rw [h1]; norm_num), by rw [h1]; exact Nat.one_le_pow _ _ hδ⟩

end Degree

section Construction

theorem w447654 {R Ω M : Type*} [CommRing R] [Field Ω] [IsAlgClosed Ω] [Algebra R Ω] [Field M]
    (ev : integralClosure R Ω →+* M)
    (hunit : ∀ c : ℤ, c ≠ 0 → IsUnit ((c : integralClosure R Ω)))
    (z : ℕ) (base : Fin 10 → integralClosure R Ω) (w478759 : Fin 10 → M)
    (hbase : ∀ i : Fin 10, i.val < z → ev (base i) = w478759 i)
    (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (hL : ∀ j : Fin 10, z ≤ j.val → w733392.E.w813283 j (m j))
    (w579418 : ∀ j : Fin 10, z ≤ j.val → aeval w478759 (m j) = 0) :
    ∃ η : Fin 10 → integralClosure R Ω, (∀ i : Fin 10, i.val < z → η i = base i) ∧
      (∀ i, ev (η i) = w478759 i) ∧ (∀ j : Fin 10, z ≤ j.val → aeval η (m j) = 0) := by
  classical
  suffices H : ∀ k, k ≤ 10 → ∃ η : Fin 10 → integralClosure R Ω,
      (∀ i : Fin 10, i.val < z → η i = base i) ∧ (∀ i : Fin 10, i.val < k → ev (η i) = w478759 i) ∧
      (∀ j : Fin 10, z ≤ j.val → j.val < k → aeval η (m j) = 0) by
    obtain ⟨η, h1, h2, h3⟩ := H 10 le_rfl
    exact ⟨η, h1, fun i => h2 i i.isLt, fun j hj => h3 j hj j.isLt⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨base, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨η, h1, h2, h3⟩ := ih (by omega)
    let j : Fin 10 := ⟨k, by omega⟩
    by_cases w881811 : k < z
    · refine ⟨η, h1, fun i hi => ?_, fun j' hz hj' => h3 j' hz (by omega)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact h2 i h
      · rw [h1 i (by omega)]; exact hbase i (by omega)
    · have w579332 : z ≤ k := by omega
      have w162880 := hL j w579332
      obtain ⟨-, hlc⟩ := w893188  j η (m j) hunit w162880
      have ht : ((w317477 j η (m j)).map ev).eval (w478759 j) = 0 := by
        rw [w331177, ← w579418    j w579332]
        apply w967822
        intro i hi
        by_cases e : i = j
        · simp [e]
        · have hlt : i.val < k    := w595267 w162880.1.1 hi e
          simp [e, h2 i hlt]
      obtain ⟨r, hr, w000881⟩ := w953751 ev _ hlc _ ht
      refine ⟨Function.update     η j r, fun i hi => ?_, fun i hi => ?_, fun j' hz hj' => ?_⟩
      · have w713276 : i ≠ j := fun e => w881811 (by rw [e] at hi; exact hi)
        rw [Function.update_of_ne w713276]; exact h1 i hi
      · by_cases e : i = j
        · rw [e, Function.update_self]; exact w000881
        · rw [Function.update_of_ne e]
          have : i.val ≠ k :=     fun h => e (Fin.ext h)
          exact h2 i (by omega)
      · by_cases e : j' = j
        · rw [e, ← w477710];      exact hr
        · have w693583 : j'.val < k := by
            have : j'.val ≠ k     := fun h => e (Fin.ext h)
            omega
          rw [w967822             (Function.update η j r) η (m j') (fun i hi => Function.update_of_ne
            (fun e' => by
              have := w066014     (hL j' hz).1.1 hi
              rw [e'] at this
              exact absurd this   (by simp [j]; omega)) _ _)]
          exact h3 j' hz w693583

end Construction

section w817985

theorem w184573 {Ω : Type*} [Field Ω] [Algebra ℚ Ω] {ι : Type*} (f : ι → Ω) :
    IntermediateField.adjoin ℚ (Set.range (fun i => (⟨f i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ :
      IntermediateField.adjoin ℚ (Set.range f)))) = ⊤ := by
  set E := IntermediateField.adjoin ℚ (Set.range f)
  set T := IntermediateField.adjoin ℚ (Set.range (fun i => (⟨f i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : E)))
  have hle : E ≤ T.map (algebraMap E Ω).toRatAlgHom := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨f i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩,
      IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩, rfl⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, hy, hyx⟩ := hle x.2
  have : y = x := Subtype.val_injective hyx
  rw [← this]; exact hy

theorem w481883 : w733392.E.w867256 := by
  intro F _ _ x z δ ξ lam mu m hδ hS
  classical
  obtain ⟨-, -, -, w075152, hm0⟩ := hS
  let σ := {i : Fin 10 // i.val < z}
  let w669257 := MvPolynomial σ ℚ
  let Ω := AlgebraicClosure (FractionRing w669257)
  let w664428 := AlgebraicClosure F
  let S := integralClosure w669257 Ω
  have w076145 : Function.Injective (algebraMap w669257 Ω) := by
    rw [IsScalarTower.algebraMap_eq w669257 (FractionRing w669257) Ω]
    exact (algebraMap (FractionRing w669257) Ω).injective.comp (IsFractionRing.injective w669257 (FractionRing w669257))
  have hinj : Function.Injective (algebraMap w669257 S) := fun a b h => w076145 (congrArg Subtype.val h)
  let w425015 : w669257 →+* w664428 := (MvPolynomial.aeval (fun i : σ => algebraMap F w664428 (ξ i.1))).toRingHom
  obtain ⟨ev, w000881⟩ := w090164 hinj w425015
  let base : Fin 10 → S := fun i => if h : i.val < z then algebraMap w669257 S (X ⟨i, h⟩) else 0
  have hunit : ∀ c : ℤ, c ≠ 0 → IsUnit (c : S) := fun c hc => by
    have := (w130445 (Q := ℚ) (A := w669257) c hc).map (algebraMap w669257 S)
    rwa [map_intCast] at this
  have hbase : ∀ i : Fin 10, i.val < z → ev (base i) = algebraMap F w664428 (ξ i) := by
    intro i hi
    simp only [base, dif_pos hi, w000881, w425015, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact MvPolynomial.aeval_X (R := ℚ) _ _
  have w579418 : ∀ j : Fin 10, z ≤ j.val → aeval (fun i => algebraMap F w664428 (ξ i)) (m j) = 0 := by
    intro j hj
    have h := w104209 (algebraMap F w664428) ξ (m j)
    rw [(hm0 j hj).1, map_zero] at h
    exact h.symm
  obtain ⟨η, w387727, w527486, w368860⟩ := w447654 ev hunit z base _ hbase m (fun j hj => (w075152 j hj).1) w579418
  let w208107 : Fin 10 → Ω := fun i => (η i : Ω)
  let E := IntermediateField.adjoin ℚ (Set.range w208107)
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  let η' : Fin 10 → E := fun i => ⟨w208107 i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  refine ⟨E, inferInstance, inferInstance, η', ?_⟩
  have hm' : ∀ j : Fin 10, z ≤ j.val → aeval η' (m j) = 0 := by
    intro j hj
    apply (algebraMap E Ω).injective
    rw [w104209, map_zero]
    have h2 := w104209 (algebraMap S Ω) η (m j)
    rw [w368860 j hj, map_zero] at h2
    exact h2.symm
  have htop : IntermediateField.adjoin ℚ (Set.range η') = ⊤ := w184573 w208107
  have hind : AlgebraicIndependent ℚ (fun i : {i : Fin 10 // i.val < z} => η' i.1) := by
    apply AlgebraicIndependent.of_comp (algebraMap E Ω).toRatAlgHom
    have e : ((algebraMap E Ω).toRatAlgHom ∘ fun i : σ => η' i.1) = (algebraMap w669257 Ω).toRatAlgHom ∘ MvPolynomial.X := by
      funext i
      simp only [Function.comp_apply, η', w208107, w387727 i.1 i.2, base, dif_pos i.2]
      rfl
    rw [e]
    exact (MvPolynomial.algebraicIndependent_X σ ℚ).map' w076145
  obtain ⟨hfin, hrank⟩ := w747640 z δ (by omega) η' m htop (fun j hj => (w075152 j hj).1)
    (fun j hj => (w075152 j hj).2.1) hm'
  refine ⟨htop, hind, w708447 z η' m (fun j hj => (w075152 j hj).1) hm', hm', hfin, hrank, ?_⟩
  intro G hG
  let ψ : MvPolynomial (Fin 10) ℚ →+* S := eval₂Hom ((algebraMap w669257 S).comp MvPolynomial.C) η
  have h1 : (algebraMap S Ω).comp ψ = (algebraMap E Ω).comp (aeval η').toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (Subsingleton.elim (((algebraMap S Ω).comp ψ).comp C)
        (((algebraMap E Ω).comp (aeval η').toRingHom).comp C)) r
    · intro i
      simp [ψ, η', w208107]
  have h2 : ev.comp ψ = (algebraMap F w664428).comp (aeval ξ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (Subsingleton.elim ((ev.comp ψ).comp C)
        (((algebraMap F w664428).comp (aeval ξ).toRingHom).comp C)) r
    · intro i
      simp [ψ, w527486]
  have hψ : ψ G = 0 := by
    apply (Subtype.val_injective : Function.Injective (algebraMap S Ω))
    have := RingHom.congr_fun h1 G
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    change algebraMap S Ω (ψ G) = algebraMap S Ω 0
    rw [this, hG, map_zero, map_zero]
  have := RingHom.congr_fun h2 G
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hψ, map_zero] at this
  exact (algebraMap F w664428).injective (by rw [← this, map_zero])

end w817985

section w065918

variable {w871030 : Type*} [Field w871030] [CharZero w871030]

omit [CharZero w871030] in
theorem w750503 (η : Fin 10 → w871030) (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    aeval η (w733392.E.w028712 j c i) = if i < j then η i - (c i : w871030) * η j else η i := by
  unfold w733392.E.w028712
  split_ifs <;> simp

omit [CharZero w871030] in
theorem w990234 (η : Fin 10 → w871030) (j : Fin 10) (c : Fin 10 → ℕ) (i : Fin 10) :
    aeval (fun k => aeval η (w733392.E.w028712 j c k)) (w733392.E.w381272 j c i) = η i := by
  unfold w733392.E.w381272
  split_ifs with h
  · simp only [map_add, map_mul, aeval_X, aeval_C, w750503, if_pos h, lt_irrefl, if_false]
    simp
  · simp [w750503, h]

theorem w330923 (z : ℕ) (η : Fin 10 → w871030) (j : Fin 10) (c : Fin 10 → ℕ) (hj : j.val < z) :
    w733392.E.w608704 z (fun i => aeval η (w733392.E.w028712 j c i)) = w733392.E.w608704 z η := by
  have hjm : η j ∈ w733392.E.w608704 z η := Algebra.subset_adjoin ⟨j, hj, rfl⟩
  apply le_antisymm
  · rw [w733392.E.w608704, Algebra.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    have w588651 : η i ∈ w733392.E.w608704 z η := Algebra.subset_adjoin ⟨i, hi, rfl⟩
    simp only [w750503]
    split_ifs
    · exact sub_mem w588651 (mul_mem (natCast_mem _ _) hjm)
    · exact w588651
  · rw [w733392.E.w608704, Algebra.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    set η' := fun i => aeval η (w733392.E.w028712 j c i)
    have h' : ∀ k : Fin 10, k.val < z → η' k ∈ w733392.E.w608704 z η' := fun k hk =>
      Algebra.subset_adjoin ⟨k, hk, rfl⟩
    have e : η i = if i < j then η' i + (c i : w871030) * η' j else η' i := by
      simp only [η', w750503, lt_irrefl, if_false]
      split_ifs <;> ring
    show η i ∈ w733392.E.w608704 z η'
    rw [e]
    split_ifs
    · exact add_mem (h' i hi) (mul_mem (natCast_mem _ _) (h' j hj))
    · exact h' i hi

theorem w582234 (z : ℕ) (η : Fin 10 → w871030) (j : Fin 10) (c : Fin 10 → ℕ) (hj : j.val < z) :
    w733392.E.w215002 z (fun i => aeval η (w733392.E.w028712 j c i)) = w733392.E.w215002 z η := by
  have hjm : η j ∈ w733392.E.w215002 z η := IntermediateField.subset_adjoin ℚ _ ⟨j, hj, rfl⟩
  apply le_antisymm
  · rw [w733392.E.w215002, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    have w588651 : η i ∈ w733392.E.w215002 z η := IntermediateField.subset_adjoin ℚ _ ⟨i, hi, rfl⟩
    simp only [w750503]
    split_ifs
    · exact sub_mem w588651 (mul_mem (natCast_mem _ _) hjm)
    · exact w588651
  · rw [w733392.E.w215002, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, hi, rfl⟩
    set η' := fun i => aeval η (w733392.E.w028712 j c i)
    have h' : ∀ k : Fin 10, k.val < z → η' k ∈ w733392.E.w215002 z η' := fun k hk =>
      IntermediateField.subset_adjoin ℚ _ ⟨k, hk, rfl⟩
    have e : η i = if i < j then η' i + (c i : w871030) * η' j else η' i := by
      simp only [η', w750503, lt_irrefl, if_false]
      split_ifs <;> ring
    show η i ∈ w733392.E.w215002 z η'
    rw [e]
    split_ifs
    · exact add_mem (h' i hi) (mul_mem (natCast_mem _ _) (h' j hj))
    · exact h' i hi

noncomputable def w199943 (j : Fin 10) (c : Fin 10 → ℕ) : Fin 10 → MvPolynomial (Fin 10) ℚ :=
  fun i => if i < j then X i - C (c i : ℚ) * X j else X i

theorem w438048 {F : Type*} [Field F] [CharZero F] (ξ : Fin 10 → F) (j : Fin 10)
    (c : Fin 10 → ℕ) (i : Fin 10) :
    aeval ξ (w199943 j c i) = aeval ξ (w733392.E.w028712 j c i) := by
  rw [w750503]
  unfold w199943
  split_ifs <;> simp

end w065918

section w284202

theorem w970635 (F : Type) [Field F] [CharZero F] (w871030 : Type) [Field w871030] [CharZero w871030] (z δ : ℕ)
    (ξ : Fin 10 → F) (m : Fin 10 → MvPolynomial (Fin 10) ℤ) (η : Fin 10 → w871030)
    (j : Fin 10) (c : Fin 10 → ℕ) (hj : j.val < z) (hG : w733392.E.w802876 z δ ξ m η) :
    w733392.E.w802876 z δ (fun i => aeval ξ (w733392.E.w028712 j c i)) (fun i => bind₁ (w733392.E.w381272 j c) (m i))
      (fun i => aeval η (w733392.E.w028712 j c i)) := by
  classical
  obtain ⟨htop, hind, hint, hm, hfin, hrank, hspec⟩ := hG
  set η' : Fin 10 → w871030 := fun i => aeval η (w733392.E.w028712 j c i) with w018422
  have w266882 : ∀ i, aeval (fun k => η' k) (w733392.E.w381272 j c i) = η i :=
    w990234 η j c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [← w266882 i]
    have hmem : ∀ k, η' k ∈ IntermediateField.adjoin ℚ (Set.range η') := fun k =>
      IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩
    unfold w733392.E.w381272
    split_ifs
    · simp only [map_add, map_mul, aeval_X, aeval_C]
      exact add_mem (hmem i) (mul_mem (by simp) (hmem j))
    · simp only [aeval_X]; exact hmem i
  ·
    let σ := {i : Fin 10 // i.val < z}
    let w266638 : σ := ⟨j, hj⟩
    let τ : σ → MvPolynomial σ ℚ := fun i => if i.1 < j then X i + C (c i.1 : ℚ) * X w266638 else X i
    let τ' : σ → MvPolynomial σ ℚ := fun i => if i.1 < j then X i - C (c i.1 : ℚ) * X w266638 else X i
    have w551961 : (bind₁ τ).comp (bind₁ τ') = AlgHom.id ℚ _ := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, bind₁_X_right, AlgHom.id_apply, τ']
      split_ifs with h
      · simp [τ, w266638, h]
      · simp [τ, h]
    have hτ : ∀ p, bind₁ τ (bind₁ τ' p) = p := fun p => DFunLike.congr_fun w551961 p
    rw [algebraicIndependent_iff_injective_aeval] at hind ⊢
    intro p q hpq
    have e : ∀ r : MvPolynomial σ ℚ, aeval (fun i : σ => η' i.1) r = aeval (fun i : σ => η i.1) (bind₁ τ' r) := by
      intro r
      rw [aeval_bind₁]
      refine congrArg (fun f => aeval f r) (funext fun i => ?_)
      simp only [τ', η', w750503]
      split_ifs <;> simp [w266638]
    rw [e, e] at hpq
    have := hind hpq
    rw [← hτ p, ← hτ q, this]
  ·
    intro i
    rw [w330923 z η j c hj]
    simp only [η', w750503]
    split_ifs
    · have hc : IsIntegral (w733392.E.w608704 z η) ((c i : ℕ) : w871030) := by
        have := isIntegral_algebraMap (R := w733392.E.w608704 z η) (A := w871030) (x := ((c i : ℕ) : w733392.E.w608704 z η))
        rwa [map_natCast] at this
      exact (hint i).sub (hc.mul (hint j))
    · exact hint i
  ·
    intro i hi
    rw [aeval_bind₁]
    have : (fun k => aeval η' (w733392.E.w381272 j c k)) = η := funext w266882
    rw [this]; exact hm i hi
  · rw [w582234 z η j c hj]; exact hfin
  · rw [w582234 z η j c hj]; exact hrank
  · intro G w736210
    have e1 : aeval η' G = aeval η (bind₁ (w199943 j c) G) := by
      rw [aeval_bind₁]
      exact congrArg (fun f => aeval f G) (funext fun i => (w438048 η j c i).symm)
    have e2 : aeval (fun i => aeval ξ (w733392.E.w028712 j c i)) G = aeval ξ (bind₁ (w199943 j c) G) := by
      rw [aeval_bind₁]
      exact congrArg (fun f => aeval f G) (funext fun i => (w438048 ξ j c i).symm)
    rw [e2]; rw [e1] at w736210; exact hspec _ w736210

end w284202

end w733392.E.w512765

namespace w733392.E

theorem w568204 : w733392.E.w867256 := w733392.E.w512765.w481883

theorem w785855 : w733392.E.w284202 := by
  intro F _ _ w871030 _ _ z δ ξ m η j c hj hG
  exact w733392.E.w512765.w970635 F w871030 z δ ξ m η j c hj hG

end w733392.E

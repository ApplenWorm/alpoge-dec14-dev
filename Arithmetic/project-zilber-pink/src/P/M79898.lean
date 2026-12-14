import P.M57148
import P.M24552

set_option autoImplicit false
noncomputable section
namespace w581521.v169275.w189078
open Polynomial IsLocalRing Matrix w581521.w397618 w581521.w397618.w534253 w581521.v974137.T

theorem v537254 {P A κ N : Type} [CommRing P] [CommRing A] [Field κ] [CommRing N] [IsDomain N] [IsIntegrallyClosed N]
    (ψ : P →+* A) (r : A →+* κ) (ρ : P →+* N) (l : N →+* κ) (hρ : Function.Surjective ρ) (hl : Function.Injective l)
    (e : l.comp ρ = r.comp ψ) (int : ψ.IsIntegral) (θ : A) (Q : P[X]) (w246276 : Q.Monic) (q0 : Q.eval₂ ψ θ = 0)
    (d0 : r (Q.derivative.eval₂ ψ θ) ≠ 0) (gen : ∀ L : Subfield κ, (∀ U : P[X], r (U.eval₂ ψ θ) ∈ L) → ∀ y, y ∈ L)
    (b : κ) (hb : r.IsIntegralElem b) : ∃ c, r (Q.derivative.eval₂ ψ θ) * b = r c := by
  letI := l.toAlgebra
  have ae : ∀ (U : P[X]) (y : κ), aeval y (U.map ρ) = U.eval₂ (r.comp ψ) y := fun U y => by
    rw [aeval_def, eval₂_map, ← e]; rfl
  have ev : ∀ U : P[X], aeval (r θ) (U.map ρ) = r (U.eval₂ ψ θ) := fun U => by rw [ae, hom_eval₂]
  have ib : IsIntegral N b := by
    letI := ψ.toAlgebra
    letI := r.toAlgebra
    letI := (r.comp ψ).toAlgebra
    haveI : IsScalarTower P A κ := IsScalarTower.of_algebraMap_eq' rfl
    haveI : Algebra.IsIntegral P A := ⟨int⟩
    obtain ⟨U, a, k⟩ : IsIntegral P b := isIntegral_trans (A := A) b hb
    exact ⟨U.map ρ, a.map ρ, (ae U b).trans k⟩
  have k := w251267 hl (r θ) (Q.map ρ) (w246276.map ρ) (by rw [ev, q0, map_zero]) (by rwa [derivative_map, ev]) (fun y => by
    obtain ⟨u, hu, v, w573381, k⟩ := Subfield.mem_closure_iff.1 (gen (Subfield.closure (Algebra.adjoin N {r θ} : Set κ))
      (fun U => Subfield.subset_closure (ev U ▸ aeval_mem_adjoin_singleton N (r θ))) y)
    have cl : Subring.closure (Algebra.adjoin N {r θ} : Set κ) ≤ (Algebra.adjoin N {r θ}).toSubring :=
      Subring.closure_le.2 fun _ => id
    by_cases v0 : v = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by rw [← k, v0, div_zero, zero_mul]⟩
    · exact ⟨u, cl hu, v, cl w573381, v0, by rw [← k, div_mul_cancel₀ _ v0]⟩) b ib
  rw [Algebra.adjoin_singleton_eq_range_aeval, derivative_map, ev] at k
  obtain ⟨U, k⟩ := k
  obtain ⟨U, rfl⟩ := map_surjective ρ hρ U
  exact ⟨_, k.symm.trans (ev U)⟩

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem w225675 {F R σ : Type} [Field F] [CommRing R] (O : ValuationSubring F) (φ : MvPolynomial σ F →+* R)
    (inj : Function.Injective φ) (G : MvPolynomial σ F) (h : (φ.comp (MvPolynomial.map O.subtype)).IsIntegralElem (φ G)) :
    ∃ G', MvPolynomial.map O.subtype G' = G := by
  obtain ⟨U, a, k⟩ := h
  rw [← hom_eval₂, map_eq_zero_iff _ inj] at k
  have i : IsIntegral (MvPolynomial σ O) G := ⟨U, a, k⟩
  rw [G.as_sum]
  refine sum_mem (S := (MvPolynomial.map O.subtype).range) fun n _ => ?_
  obtain ⟨c, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (MvPolynomial.isIntegral_iff_isIntegral_coeff.1 i n)
  exact ⟨MvPolynomial.monomial n c, by rw [MvPolynomial.map_monomial, ← e]; rfl⟩

variable {T : w534253}
theorem w546397 {ι : Type} {j : ℕ} (t : Finset ι) (f : ι → T.R) (h : ∀ i ∈ t, T.v593690 j (f i)) : T.v593690 j (∑ i ∈ t, f i) :=
  fun s x => by simp only [map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i k => h i k s x
theorem w225023 (a : ℤ) {f : T.R} (h : T.v593690 1 f) : T.v593690 1 (a * f) := by
  simpa using w288762 (w185959 (T := T) (a : w340002)) h

theorem hom {σ : Type} (x : σ → T.R) (hx : ∀ i, T.v593690 1 (x i)) (θ : T.R) (hθ : T.v593690 1 θ)
    [IsIntegrallyClosed (Algebra.adjoin w340002 (Set.range x))] (i : IsIntegral (Algebra.adjoin w340002 (Set.range x)) θ) :
    T.v593690 ((minpoly (Algebra.adjoin w340002 (Set.range x)) θ).natDegree - 1)
      (aeval θ (minpoly (Algebra.adjoin w340002 (Set.range x)) θ).derivative) := by
  have co : ∀ q ∈ Algebra.adjoin w340002 (Set.range x), ∀ j, (T.w868153 q).coeff j ∈ Algebra.adjoin w340002 (Set.range x) := fun q k => by
    induction k using Algebra.adjoin_induction with
    | mem y k =>
      obtain ⟨i, rfl⟩ := k
      intro j
      rw [w929262 (hx i), coeff_monomial]
      split_ifs
      exacts [Algebra.subset_adjoin ⟨i, rfl⟩, zero_mem _]
    | algebraMap c =>
      intro j
      rw [w929262 (w185959 c), coeff_monomial]
      split_ifs
      exacts [Subalgebra.algebraMap_mem _ c, zero_mem _]
    | add a b _ _ ha hb => intro j; rw [map_add, coeff_add]; exact add_mem (ha j) (hb j)
    | mul a b _ _ ha hb => intro j; rw [map_mul, coeff_mul]; exact sum_mem fun n _ => mul_mem (ha _) (hb _)
  generalize Algebra.adjoin w340002 (Set.range x) = B at *
  have w246276 := minpoly.monic i
  have q0 := minpoly.aeval B θ
  have w544947 := fun U => minpoly.IsIntegrallyClosed.degree_le_of_ne_zero (R := B) (s := θ) (p := U)
  generalize minpoly B θ = Q at *
  have w857491 : ∀ n, T.v593690 n (θ ^ n) := fun n => by simpa using w524589 hθ n
  let q : ℕ → B := fun n => ⟨_, co _ (Q.coeff n).2 (Q.natDegree - n)⟩
  rw [aeval_eq_sum_range, Finset.sum_range_succ, w246276.coeff_natDegree, one_smul] at q0
  have w087246 : ∑ n ∈ Finset.range Q.natDegree, q n • θ ^ n + θ ^ Q.natDegree = 0 := by
    have := congrArg (fun f => (T.w868153 f).coeff Q.natDegree) q0
    simp only [map_add, map_sum, coeff_add, finset_sum_coeff, map_zero, coeff_zero] at this
    rw [w929262 (w857491 _), coeff_monomial, if_pos rfl] at this
    rw [← this]
    congr 1
    refine Finset.sum_congr rfl fun n k => ?_
    rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_mul, w929262 (w857491 n)]
    conv_rhs => rw [← Nat.sub_add_cancel (Finset.mem_range.1 k).le, coeff_mul_monomial]
  have u0 : ∑ n ∈ Finset.range Q.natDegree, monomial n (Q.coeff n - q n) = 0 := by
    by_contra n0
    refine (w544947 _ n0 ?_).not_gt ?_
    · simp only [map_sum, aeval_monomial, ← Algebra.smul_def, sub_smul, Finset.sum_sub_distrib]
      rw [eq_neg_of_add_eq_zero_left q0, eq_neg_of_add_eq_zero_left w087246, sub_self]
    · rw [degree_eq_natDegree w246276.ne_zero]
      refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun n k => ?_)
      exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast Finset.mem_range.1 k)
  have dq : ∀ n, T.v593690 (Q.natDegree - n) (Q.coeff n).1 := fun n => by
    rcases lt_trichotomy n Q.natDegree with k | k | k
    · have := congrArg (coeff · n) u0
      simp only [finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, k, if_true, coeff_zero] at this
      rw [sub_eq_zero.1 this]
      exact w279595 _ _
    · rw [k, w246276.coeff_natDegree, Nat.sub_self]; exact w708451 T
    · rw [coeff_eq_zero_of_natDegree_lt k]; exact w954284 T _
  rw [aeval_eq_sum_range]
  refine w546397 _ _ fun n k => ?_
  have w456038 := natDegree_derivative_le Q
  have w475049 := Finset.mem_range.1 k
  have := w288762 (w288762 (dq (n + 1)) (w185959 (T := T) ((n : w340002) + 1))) (w857491 n)
  rw [show Q.natDegree - (n + 1) + 0 + n = Q.natDegree - 1 by omega] at this
  simpa [coeff_derivative, Subalgebra.smul_def] using this

theorem w529718 {m : T.w558391} {V : ValuationSubring ℂ} {a : m.A V ⊤} (h : a ∈ m.v657442 V ⊤) :
    ∃ c ∈ maximalIdeal (V.comap (algebraMap w340002 ℂ)), ∃ b ∈ m.A V ⊤, a.1 = algebraMap w340002 T.R c.1 * b := by
  induction h using Submodule.span_induction with
  | mem a k =>
    obtain ⟨c, k, e⟩ := k
    exact ⟨⟨c, (V.valuation_le_one_iff _).1 k.le⟩, (ValuationSubring.valuation_lt_one_iff _ _).2 ((w308652 V _ c).2 k), 1,
      one_mem _, by rw [e, mul_one]⟩
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | add a a' _ _ ha ha' =>
    obtain ⟨c, k, b, hb, e⟩ := ha
    obtain ⟨c', k', b', hb', e'⟩ := ha'
    rcases ValuationRing.dvd_total c c' with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨c, k, b + algebraMap w340002 T.R t.1 * b', add_mem hb (mul_mem (m.w320738 t.2) hb'), by
        rw [Subring.coe_add, e, e', MulMemClass.coe_mul, map_mul]; ring⟩
    · exact ⟨c', k', algebraMap w340002 T.R t.1 * b + b', add_mem (mul_mem (m.w320738 t.2) hb) hb', by
        rw [Subring.coe_add, e, e', MulMemClass.coe_mul, map_mul]; ring⟩
  | smul t a _ ha =>
    obtain ⟨c, k, b, hb, e⟩ := ha
    exact ⟨c, k, t.1 * b, mul_mem t.2 hb, by rw [smul_eq_mul, Subring.coe_mul, e]; ring⟩

theorem v892529 {m : T.w558391} {V : ValuationSubring ℂ} {σ : Type} [Finite σ] (x : σ → T.R) (xA : ∀ i, x i ∈ m.A V ⊤) (θ : m.A V ⊤)
    (w465623 : AlgebraicIndependent w340002 x) [IsIntegrallyClosed (Algebra.adjoin w340002 (Set.range x))] (A₀ : Subring T.R)
    (le : ∀ S : Subring T.R, (∀ c : w340002, (c : ℂ) ∈ V → algebraMap w340002 T.R c ∈ S) → (∀ i, x i ∈ S) → A₀ ≤ S)
    (w174531 : ∀ i, IsIntegral A₀ (m.z i)) (w633411 : IsIntegral A₀ θ.1) (hD : ∀ D : m.A V ⊤, D.1 = aeval θ.1 (minpoly A₀ θ.1).derivative →
      D ∉ m.v657442 V ⊤ ∧ ∀ i, D.1 * m.z i ∈ Algebra.adjoin A₀ {θ.1}) {κ : Type} [Field κ] (r : m.A V ⊤ →+* κ) (hr : w583508 r) :
    ∃ D' : m.A V ⊤, D'.1 = aeval θ.1 (minpoly (Algebra.adjoin w340002 (Set.range x)) θ.1).derivative ∧ r D' ≠ 0 ∧
      ∀ b, r.IsIntegralElem b → ∃ c : m.A V ⊤, r D' * b = r c := by
  let O := V.comap (algebraMap w340002 ℂ)
  let φ : MvPolynomial σ w340002 →+* T.R := (MvPolynomial.aeval x : MvPolynomial σ w340002 →ₐ[w340002] T.R)
  have w806037 : Function.Injective φ := w465623
  let φ' : MvPolynomial σ O →+* T.R := φ.comp (MvPolynomial.map O.subtype)
  have w288741 : ∀ c : O, φ' (.C c) = algebraMap w340002 T.R c.1 := fun c => by simp [φ', φ]
  have w417473 : ∀ i, φ' (.X i) = x i := fun i => by simp [φ', φ]
  have w306849 : ∀ G, φ' G ∈ m.A V ⊤ := fun G => by
    induction G using MvPolynomial.induction_on with
    | C c => exact w288741 c ▸ m.w320738 c.2
    | add a b ha hb => exact map_add φ' a b ▸ add_mem ha hb
    | mul_X a i ha => rw [map_mul, w417473]; exact mul_mem ha (xA i)
  let ψ : MvPolynomial σ O →+* m.A V ⊤ := φ'.codRestrict _ w306849
  have w294099 : ∀ U : (MvPolynomial σ O)[X], ∀ a : m.A V ⊤, (U.eval₂ ψ a).1 = U.eval₂ φ' a.1 := fun U a =>
    hom_eval₂ U ψ (m.A V ⊤).subtype a
  have l1 : A₀ ≤ φ'.range := le _ (fun c k => ⟨.C ⟨c, k⟩, w288741 _⟩) fun i => ⟨_, w417473 i⟩
  have w384715 : ∀ U : T.R[X], U.Monic → (∀ n, U.coeff n ∈ φ'.range) → ∃ U' : (MvPolynomial σ O)[X], U'.map φ' = U ∧ U'.Monic :=
    fun U a k => let ⟨U', e, _, b⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := φ') U).2 k) a; ⟨U', e, b⟩
  have up : ∀ f, IsIntegral A₀ f → φ'.IsIntegralElem f := fun f ⟨U, a, k⟩ => by
    obtain ⟨U', e, b⟩ := w384715 (U.map A₀.subtype) (a.map _) fun n => by rw [coeff_map]; exact l1 (U.coeff n).2
    exact ⟨U', b, by rw [eval₂_eq_eval_map, e, eval_map]; exact k⟩
  have iA : ∀ f ∈ m.A V ⊤, φ'.IsIntegralElem f := by
    letI := φ'.toAlgebra
    exact m.w349825 (S := (integralClosure (MvPolynomial σ O) T.R).toSubring)
      (fun c k => w288741 ⟨c, k⟩ ▸ (isIntegral_algebraMap (x := (.C ⟨c, k⟩ : MvPolynomial σ O)))) fun i => up _ (w174531 i)
  have w982777 : ψ.IsIntegral := fun a => let ⟨U, b, k⟩ := iA a.1 a.2; ⟨U, b, Subtype.ext ((w294099 U a).trans k)⟩
  have w510753 : ∀ f ∈ Algebra.adjoin w340002 (Set.range x), φ'.IsIntegralElem f → f ∈ φ'.range := fun f k i => by
    rw [Algebra.adjoin_range_eq_range_aeval] at k
    obtain ⟨G, rfl⟩ := k
    obtain ⟨G', rfl⟩ := w225675 O φ w806037 G i
    exact ⟨G', rfl⟩
  have w079641 : A₀ ≤ (Algebra.adjoin w340002 (Set.range x)).toSubring :=
    le _ (fun c _ => Subalgebra.algebraMap_mem _ c) fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  generalize Algebra.adjoin w340002 (Set.range x) = B at *
  let j : A₀ →+* B := A₀.subtype.codRestrict B fun a => w079641 a.2
  have w022695 : (algebraMap B T.R).comp j = algebraMap A₀ T.R := rfl
  have w411608 : IsIntegral B θ.1 := w633411.map_of_comp_eq j (.id _) rfl
  obtain ⟨H, hH⟩ := minpoly.isIntegrallyClosed_dvd w411608 (p := (minpoly A₀ θ.1).map j)
    (by rw [aeval_def, eval₂_map, w022695]; exact minpoly.aeval A₀ θ.1)
  have w246276 := minpoly.monic w411608
  have q0 := minpoly.aeval B θ.1
  have mp := minpoly.monic w633411
  generalize minpoly B θ.1 = Q at *
  generalize minpoly A₀ θ.1 = P at *
  have w005041 : H.Monic := w246276.of_mul_monic_left (hH ▸ mp.map j)
  have e1 : P.map (algebraMap A₀ T.R) = Q.map (algebraMap B T.R) * H.map (algebraMap B T.R) := by
    rw [← Polynomial.map_mul, ← hH, Polynomial.map_map, w022695]
  have lq : ∀ U : B[X], U.Monic → U.map (algebraMap B T.R) ∣ P.map (algebraMap A₀ T.R) →
      ∃ U' : (MvPolynomial σ O)[X], U'.map φ' = U.map (algebraMap B T.R) ∧ U'.Monic := fun U a k =>
    w384715 _ (a.map _) fun n => w510753 _ (by rw [coeff_map]; exact (U.coeff n).2) (up _ (isIntegral_coeff_of_dvd P _ mp (a.map _) k n))
  obtain ⟨Q', eq, w962886⟩ := lq Q w246276 ⟨_, e1⟩
  obtain ⟨H', w766643, -⟩ := lq H w005041 ⟨_, e1.trans (mul_comm _ _)⟩
  have ae : ∀ {S : Type} [CommRing S] [Algebra S T.R] (U : S[X]), aeval θ.1 U = (U.map (algebraMap S T.R)).eval θ.1 :=
    fun U => by rw [aeval_def, eval_map]
  rw [ae] at q0
  obtain ⟨d0, w833574⟩ := hD ((Q'.derivative * H').eval₂ ψ θ) (by
    rw [w294099, ae, eval₂_eq_eval_map, ← derivative_map, e1, Polynomial.map_mul, ← derivative_map, eq, w766643, derivative_mul, eval_add,
      eval_mul (p := Q.map _), q0, zero_mul, add_zero])
  have d1 : r ((Q'.derivative * H').eval₂ ψ θ) ≠ 0 := mt (hr.1 _).1 d0
  have d2 : r (Q'.derivative.eval₂ ψ θ) ≠ 0 := fun k => d1 (by rw [eval₂_mul, map_mul, k, zero_mul])
  let l₀ : ResidueField O →+* κ := Ideal.Quotient.lift _ (r.comp (ψ.comp MvPolynomial.C)) fun c k =>
    (hr.1 _).2 (w558391.w891931 ((w308652 V _ c.1).1 ((O.valuation_lt_one_iff c).1 k)) _ (w288741 c))
  let l : MvPolynomial σ (ResidueField O) →+* κ := MvPolynomial.eval₂Hom l₀ fun i => r (ψ (.X i))
  have w528699 := MvPolynomial.map_surjective (σ := σ) (residue O) residue_surjective
  have e : l.comp (MvPolynomial.map (residue O)) = r.comp ψ := MvPolynomial.ringHom_ext
    (fun c => by simp only [l, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C]; rfl)
    fun i => by simp only [l, RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
  have m768693 := MvPolynomial.map_injective (σ := σ) O.subtype Subtype.val_injective
  have li : Function.Injective l := (injective_iff_map_eq_zero l).2 fun G k => by
    obtain ⟨G, rfl⟩ := w528699 G
    obtain ⟨c, hc, b, hb, w456038⟩ := w529718 ((hr.1 (ψ G)).1 ((RingHom.congr_fun e G).symm.trans k))
    replace w456038 : φ' G = algebraMap w340002 T.R c.1 * b := w456038
    by_cases c0 : c.1 = 0
    · have : G = 0 := (w806037.comp m768693) (show φ' G = φ' 0 by rw [w456038, c0, map_zero, map_zero, zero_mul])
      rw [this, map_zero]
    have w475049 : φ (.C c.1⁻¹ * MvPolynomial.map O.subtype G) = b := by
      rw [map_mul, show φ (MvPolynomial.map O.subtype G) = _ from w456038, show φ (.C c.1⁻¹) = algebraMap w340002 T.R c.1⁻¹ by simp [φ],
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ c0, map_one, one_mul]
    obtain ⟨G', w303567⟩ := w225675 O φ w806037 _ (w475049 ▸ iA b hb)
    have : G = .C c * G' := (w806037.comp m768693) (show φ' G = φ' _ by
      rw [map_mul, w288741, w456038, ← w475049, ← w303567]; rfl)
    rw [this, map_mul, MvPolynomial.map_C, (residue_eq_zero_iff c).2 hc, map_zero, zero_mul]
  refine ⟨Q'.derivative.eval₂ ψ θ, by rw [w294099, ae, eval₂_eq_eval_map, ← derivative_map, ← derivative_map, eq], d2,
    v537254 ψ r _ l w528699 li e w982777 θ Q' w962886 (Subtype.ext (by rw [w294099, eval₂_eq_eval_map, eq]; exact q0)) d2 fun L hL y => ?_⟩
  have s1 : ∀ f ∈ Algebra.adjoin A₀ {θ.1}, f ∈ (eval₂RingHom φ' θ.1).range := fun f k => by
    induction k using Algebra.adjoin_induction with
    | mem y k => exact ⟨X, (eval₂_X _ _).trans k.symm⟩
    | algebraMap c => exact let ⟨G, k⟩ := l1 c.2; ⟨C G, (eval₂_C _ _).trans k⟩
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb
  have s2 : m.A V ⊤ ≤ (L.toSubring.comap r).map (m.A V ⊤).subtype := by
    refine m.w349825 (fun c k => ⟨_, hL (C (.C ⟨c, k⟩)), (w294099 _ _).trans ((eval₂_C _ _).trans (w288741 _))⟩) fun i => ⟨w470140 m V i, ?_, rfl⟩
    obtain ⟨U, k⟩ := s1 _ (w833574 i)
    have w456038 : U.eval₂ ψ θ = (Q'.derivative * H').eval₂ ψ θ * w470140 m V i := Subtype.ext ((w294099 _ _).trans k)
    have w475049 := div_mem (hL U) (hL (Q'.derivative * H'))
    rwa [w456038, map_mul, mul_div_cancel_left₀ _ d1] at w475049
  have w624511 : ∀ a, r a ∈ L := fun a => by
    obtain ⟨a', k, e⟩ := s2 a.2
    exact (Subtype.ext e : a' = a) ▸ k
  obtain ⟨a, a', rfl⟩ := hr.2 y
  exact div_mem (w624511 a) (w624511 a')

theorem w053096 : w760230 := by
  intro T m K π s _
  by_cases h : ∃ K' V p, m.w767388 V K' π s p
  swap
  · exact ⟨0, 0, w954284 T 0, fun K' V p _ _ g => (h ⟨K', V, p, g⟩).elim⟩
  obtain ⟨K₁, V₁, p₁, g₁⟩ := h
  let x := π.map (Int.cast : ℤ → T.R) *ᵥ m.z
  have w465623 : AlgebraicIndependent w340002 x := g₁.w853816.1
  haveI : IsIntegrallyClosed (Algebra.adjoin w340002 (Set.range x)) := IsIntegrallyClosed.of_equiv w465623.aevalEquiv.toRingEquiv
  have le : ∀ V K' (S : Subring T.R), (∀ c : w340002, (c : ℂ) ∈ V → algebraMap w340002 T.R c ∈ S) → (∀ i, x i ∈ S) →
      Subring.closure ((T.w220534 V K' : Set T.R) ∪ Set.range x) ≤ S := fun V K' S c z =>
    Subring.closure_le.2 (by rintro _ (⟨b, a, rfl⟩ | ⟨i, rfl⟩); exacts [c b a.1, z i])
  have w633411 : ∀ S : Subring T.R, (∀ i, IsIntegral S (m.z i)) → IsIntegral S (∑ i, s i • m.z i) := fun S k =>
    sum_mem (S := integralClosure S T.R) fun i _ => zsmul_mem (k i) _
  refine ⟨_, _, hom x (fun i => w546397 _ _ fun j _ => w225023 (π i j) (m.w617143 j)) (∑ i, s i • m.z i)
    (w546397 _ _ fun j _ => zsmul_eq_mul (m.z j) (s j) ▸ w225023 (s j) (m.w617143 j)) ?_, fun K' V p _ _ g κ _ r hr => ?_⟩
  · have l := le V₁ K₁ (Algebra.adjoin w340002 (Set.range x)).toSubring (fun c _ => Subalgebra.algebraMap_mem _ c)
      fun i => Algebra.subset_adjoin ⟨i, rfl⟩
    exact (w633411 _ g₁.w853816.2.1).map_of_comp_eq ((Subring.subtype _).codRestrict _ fun a => l a.2) (.id _) rfl
  · exact v892529 x (fun i => sum_mem fun j _ => mul_mem (intCast_mem _ (π i j)) (m.w643224 V j))
      ⟨_, sum_mem fun i _ => zsmul_mem (m.w643224 V i) (s i)⟩ w465623 _ (le V K') g.w853816.2.1 (w633411 _ g.w853816.2.1) g.w853816.2.2 r hr

theorem v966035 : w913123 := w044051 w053096

end w581521.v169275.w189078

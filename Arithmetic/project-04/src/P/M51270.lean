import P.M32657

set_option autoImplicit false
noncomputable section
namespace w258468.w864412
open MvPolynomial hiding funext
open Set w955610 w803620
variable {k K S κ : Type} [Field k] [Field K] [Field S] [Algebra k K] [Algebra k S]

theorem w516919 {A : Type} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] (χ : Polynomial A →+* S)
    (h : Function.Injective (χ.comp Polynomial.C)) : ∃ q, ¬ IsUnit q ∧ ∀ p, χ p = 0 → q ∣ p := by
  by_cases b : RingHom.ker χ = ⊥
  · exact ⟨0, not_isUnit_zero, fun p e => by rw [Ideal.mem_bot.1 (b.le e)]⟩
  obtain ⟨q, m, w837989⟩ := (RingHom.ker_isPrime χ).exists_mem_prime_of_ne_bot b
  refine ⟨q, w837989.not_isUnit, fun p e => ?_⟩
  have d : q.natDegree ≠ 0 := fun z => w837989.ne_zero (by
    rw [Polynomial.eq_C_of_natDegree_eq_zero z] at m ⊢
    rw [h (m.trans (map_zero _).symm), map_zero])
  have pr := w837989.irreducible.isPrimitive d
  let _ : Algebra (FractionRing A) S := (IsFractionRing.lift h).toAlgebra
  have ev : ∀ p : Polynomial A, Polynomial.aeval (χ Polynomial.X) (p.map (algebraMap A (FractionRing A))) = χ p := fun p => by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, show (algebraMap (FractionRing A) S).comp (algebraMap A _) = χ.comp Polynomial.C from
      RingHom.ext (IsFractionRing.lift_algebraMap h), ← Polynomial.hom_eval₂, Polynomial.eval₂_C_X]
  refine pr.dvd_of_fraction_map_dvd_fraction_map (K := FractionRing A) (by_contra fun n => ?_)
  obtain ⟨a, b, c⟩ := (pr.irreducible_iff_irreducible_map_fraction_map (K := FractionRing A)).1 w837989.irreducible |>.coprime_iff_not_dvd.2 n
  have := congrArg (Polynomial.aeval (χ Polynomial.X)) c
  rw [map_add, map_mul, map_mul, ev, ev, e, show χ q = 0 from m, mul_zero, mul_zero, add_zero, map_one] at this
  exact zero_ne_one this

theorem w755245 {r : κ → S} {j₁ : κ} (h : AlgebraicIndependent k fun j : {j // j ≠ j₁} => r j) :
    ∃ q : MvPolynomial κ k, ¬ IsUnit q ∧ ∀ p, aeval r p = 0 → q ∣ p := by
  classical
  obtain ⟨e, he⟩ : ∃ e : MvPolynomial κ k ≃ₐ[k] Polynomial (MvPolynomial {j // j ≠ j₁} k), ∀ a, e (rename Subtype.val a) = .C a :=
    ⟨(renameEquiv k (Equiv.optionSubtypeNe j₁).symm).trans (optionEquivLeft k _), fun a => by
      induction a using MvPolynomial.induction_on with
      | C c => simp [optionEquivLeft_C]
      | add a b p q => rw [map_add, map_add, map_add, p, q]
      | mul_X a j p =>
        rw [map_mul, map_mul, map_mul, p]
        simp [Equiv.optionSubtypeNe_symm_of_ne j.2, optionEquivLeft_X_some]⟩
  obtain ⟨q, a, b⟩ := w516919 (((aeval r).comp e.symm.toAlgHom : _ →ₐ[k] S) : _ →+* S) fun a b c => h (by
    have : aeval r (e.symm (.C a)) = aeval r (e.symm (.C b)) := c
    rwa [← he, ← he, e.symm_apply_apply, e.symm_apply_apply, aeval_rename, aeval_rename] at this)
  refine ⟨e.symm q, fun u => a (by simpa using u.map e), fun p z => ?_⟩
  simpa using map_dvd e.symm (b (e p) ((congrArg (aeval r) (e.symm_apply_apply p)).trans z))

variable [Fintype κ]

theorem v121055 {ν : Type} [Fintype ν] {r : κ → S} {w : ν → S} (tb : IsTranscendenceBasis k w)
    (c : Fintype.card κ = Fintype.card ν + 1) (a : ∀ j, IsAlgebraic (Algebra.adjoin k (range r)) (w j)) :
    ∃ j₁ : κ, AlgebraicIndependent k fun j : {j // j ≠ j₁} => r j := by
  classical
  have : Algebra.IsAlgebraic (Algebra.adjoin k (range r)) S :=
    ⟨fun x => IsAlgebraic.adjoin_of_forall_isAlgebraic (by rintro _ ⟨⟨j, rfl⟩, -⟩; exact a j) (tb.isAlgebraic.1 x)⟩
  obtain ⟨s, hs, w684822⟩ := exists_isTranscendenceBasis_subset (R := k) (range r)
  have := ((finite_range r).subset hs).fintype
  choose β hβ using fun x : s => hs x.2
  have e : Fintype.card {x // x ∈ s} = Fintype.card ν := by simpa using w684822.cardinalMk_eq tb
  obtain ⟨j₁, h⟩ := Finset.card_eq_one.1 (show (Finset.univ.image β)ᶜ.card = 1 by
    rw [Finset.card_compl, Finset.card_image_of_injective _ fun x x' q => Subtype.ext (by rw [← hβ, q, hβ]), Finset.card_univ]
    omega)
  have g : ∀ j : {j // j ≠ j₁}, ∃ x, β x = j := fun j => by_contra fun n =>
    j.2 (Finset.mem_singleton.1 (h ▸ Finset.mem_compl.2 (by simpa using n)))
  choose γ hγ using g
  refine ⟨j₁, ?_⟩
  rw [show (fun j : {j // j ≠ j₁} => r j) = Subtype.val ∘ γ from funext fun j => by rw [← hγ, hβ]; rfl]
  exact w684822.1.comp γ fun j j' q => Subtype.ext (by rw [← hγ, q, hγ])

theorem w213143 {R : Type} [CommRing R] (g : R →+* K) {a : K} (h : ∀ O : ValuationSubring K, (∀ r, g r ∈ O) → a ∈ O) :
    ∃ q : Polynomial R, q.Monic ∧ q.eval₂ g a = 0 := by
  have m : a ∈ (integralClosure (Subring.closure (g.range : Set K)) K).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    exact fun V => h V.1 fun r => V.2 ⟨r, rfl⟩
  obtain ⟨p, m, e⟩ := (mem_integralClosure_iff _ _).1 (Subalgebra.mem_toSubring.1 m)
  obtain ⟨q, w087246, -, w105579⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := g)
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
      rw [Polynomial.coeff_map]
      exact (Subring.closure_eq g.range).le (p.coeff n).2) (m.map (algebraMap _ K))
  rw [← Polynomial.eval_map, ← w087246, Polynomial.eval_map] at e
  exact ⟨q, w105579, e⟩

omit [Fintype κ] in
theorem w642268 {A : Type} [CommRing A] [Algebra k A] (ψ : A →ₐ[k] K) (i : Function.Injective ψ) (φ : A →ₐ[k] S) (t : κ → A) {a : A}
    (h : ∀ O : ValuationSubring K, Over k O → (∀ j, ψ (t j) ∈ O) → ψ a ∈ O) :
    IsAlgebraic (Algebra.adjoin k (range fun j => φ (t j))) (φ a) := by
  obtain ⟨f, hf⟩ : ∃ f : MvPolynomial κ k →+* A, f = (aeval t : _ →ₐ[k] A) := ⟨_, rfl⟩
  obtain ⟨q, w105579, e⟩ := w213143 ((ψ : A →+* K).comp f) fun O m => h O (fun c => by simpa [hf] using m (C c)) fun j => by
    simpa [hf] using m (X j)
  have z : q.eval₂ f a = 0 := i ((Polynomial.hom_eval₂ q f (ψ : A →+* K) a).trans (e.trans (map_zero _).symm))
  refine IsIntegral.isAlgebraic ⟨q.map (((φ : A →+* S).comp f).codRestrict _ fun P => ?_), w105579.map _, ?_⟩
  · rw [Algebra.adjoin_range_eq_range_aeval, hf]
    exact ⟨P, (comp_aeval_apply _ φ P).symm⟩
  · rw [Polynomial.eval₂_map]
    exact (Polynomial.hom_eval₂ q f (φ : A →+* S) a).symm.trans ((congrArg _ z).trans (map_zero _))

variable {O : ValuationSubring K} {y : κ → K}

theorem v454453 (o : Over k O) (c : k) (d : κ →₀ ℕ) : O.valuation (algebraMap k K c * ∏ i, y i ^ d i) ≤ ht y O ^ d.degree := by
  rw [map_mul, map_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o c))).trans (Finset.prod_le_prod fun i _ => ?_)
  rw [map_pow]
  exact pow_le_pow_left' (le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (y i)) (Finset.mem_univ i))) _

theorem w236842 (o : Over k O) {p : MvPolynomial κ k} {δ : ℕ} (l : p.totalDegree ≤ δ) : O.valuation (aeval y p) ≤ ht y O ^ δ := by
  rw [aeval_def, eval₂_eq']
  exact O.valuation.map_sum_le fun d m => (v454453 o _ d).trans (pow_le_pow_right₀ (le_max_left _ _) ((le_totalDegree m).trans l))

theorem w443571 {T : MvPolynomial κ k} {δ : ℕ} (h : T.IsHomogeneous δ) (c : K) (z : κ → K) :
    aeval (fun j => c * z j) T = c ^ δ * aeval z T := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun d m => ?_
  rw [← Finsupp.degree_eq_sum, show d.degree = δ from by_contra fun n => mem_support_iff.1 m (h.coeff_eq_zero n), mul_left_comm]

theorem v467638 (o : Over k O) (w465623 : AlgebraicIndependent k y) {j₀ : κ} (h1 : 1 < ht y O) (h2 : O.valuation (y j₀) = ht y O)
    (h : ∀ Q : MvPolynomial {j // j ≠ j₀} k, Q ≠ 0 → O.valuation (aeval (fun j : {j // j ≠ j₀} => y j / y j₀) Q) = 1)
    {p : MvPolynomial κ k} (p0 : p ≠ 0) : O.valuation (aeval y p) = ht y O ^ p.totalDegree := by
  classical
  have w253539 := w465623.ne_zero j₀
  obtain ⟨T, hT⟩ : ∃ T, T = homogeneousComponent p.totalDegree p := ⟨_, rfl⟩
  have w744651 : T ≠ 0 := fun z => by
    obtain ⟨d, m, e⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 p0) fun s : κ →₀ ℕ => s.sum fun _ e => e
    have := coeff_homogeneousComponent p.totalDegree p d
    rw [← hT, z, ite_eq_left (show d.degree = p.totalDegree from e.symm)] at this
    exact mem_support_iff.1 m this.symm
  have e : aeval y T = y j₀ ^ p.totalDegree * aeval (fun j : {j // j ≠ j₀} => y j / y j₀)
      (aeval (fun j => if n : j = j₀ then 1 else X ⟨j, n⟩) T : MvPolynomial {j // j ≠ j₀} k) := by
    rw [comp_aeval_apply, ← w443571 (hT ▸ homogeneousComponent_isHomogeneous _ _)]
    refine congrArg (aeval · T) (funext fun j => ?_)
    split_ifs with n
    · rw [map_one, mul_one, n]
    · rw [aeval_X, mul_div_cancel₀ _ w253539]
  have v : O.valuation (aeval y T) = ht y O ^ p.totalDegree := by
    rw [e, map_mul, map_pow, h2, h _ fun z => w744651 (w465623.eq_zero_of_aeval_eq_zero _ (by rw [e, z, map_zero, mul_zero])), mul_one]
  rw [← v]
  refine O.valuation.map_eq_of_sub_lt ?_
  rw [v, ← map_sub, aeval_def, eval₂_eq']
  refine O.valuation.map_sum_lt (pow_ne_zero _ (zero_lt_one.trans h1).ne') fun d m => (v454453 o _ d).trans_lt (pow_lt_pow_right₀ h1 ?_)
  rw [mem_support_iff, coeff_sub, hT, coeff_homogeneousComponent] at m
  split_ifs at m with n
  · exact (m (sub_self _)).elim
  · exact lt_of_le_of_ne (le_totalDegree (mem_support_iff.2 (sub_ne_zero.1 m))) n

variable [CharZero k] {σ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] {x : ι → K} {b : ι} {u : σ → K} {i : σ}

theorem w674535 (w269440 : w866873) (fg : v021549 k K) (d : w220459 k O u i) : ∃ (A S : Type) (_ : CommRing A) (_ : Field S) (_ : Algebra k A)
    (_ : Algebra k S) (ψ : A →ₐ[k] K) (φ : A →ₐ[k] S) (w : {j // j ≠ i} → A), Function.Injective ψ ∧ (∀ a, a ∈ O ↔ ∃ c, ψ c = a) ∧
      (∀ a, φ a = 0 ↔ O.valuation (ψ a) < 1) ∧ (∀ j, ψ (w j) = u j) ∧ IsTranscendenceBasis k fun j => φ (w j) := by
  obtain ⟨⟨-, o⟩, w736026, -, -, -, w398963⟩ := w269440 k K fg σ O u i d
  let _ : Algebra k O := ((algebraMap k K).codRestrict O o).toAlgebra
  let _ : Algebra k (IsLocalRing.ResidueField O) := ((IsLocalRing.residue O).comp (algebraMap k O)).toAlgebra
  exact ⟨O, IsLocalRing.ResidueField O, _, _, _, _, ⟨O.subtype, fun _ => rfl⟩, ⟨IsLocalRing.residue O, fun _ => rfl⟩, fun j => ⟨_, w736026 j⟩,
    Subtype.val_injective, fun a => ⟨fun m => ⟨⟨a, m⟩, rfl⟩, fun ⟨c, e⟩ => e ▸ c.2⟩,
    fun a => (IsLocalRing.residue_eq_zero_iff a).trans (O.valuation_lt_one_iff a), fun _ => rfl,
    (w398963 _ (IsLocalRing.residue O) _ IsLocalRing.residue_surjective inferInstance (fun c => ⟨o c, rfl⟩) fun j => ⟨_, rfl⟩).2⟩

omit [Fintype ι] in
theorem v537254 (w269440 : w866873) (fg : v021549 k K) (tb : IsTranscendenceBasis k y) (d : w220459 k O u i)
    (hu : ∀ j ≠ i, u j ∈ range fun l => x l / x b) {t : κ → K} {Y : K} (t0 : ∀ j, t j ∈ O) (v : O.valuation (x b / Y) = 1)
    (h : ∀ O : ValuationSubring K, Over k O → (∀ j, t j ∈ O) → ∀ l, x l / Y ∈ O) :
    ∃ j₁ : κ, (∀ Q : MvPolynomial {j // j ≠ j₁} k, Q ≠ 0 → O.valuation (aeval (fun j : {j // j ≠ j₁} => t j) Q) = 1) ∧
      ∃ q : MvPolynomial κ k, ¬ IsUnit q ∧ ∀ p, O.valuation (aeval t p) < 1 → q ∣ p := by
  obtain ⟨A, S, _, _, _, _, ψ, φ, w, inj, mem, z, hw, w731930⟩ := w674535 w269440 fg d
  choose a ha using fun l => (mem _).1 (h O (w269440 k K fg σ O u i d).1.2 t0 l)
  choose t' ht using fun j => (mem _).1 (t0 j)
  obtain rfl := funext ht
  have al := fun l => w642268 ψ inj φ t' (a := a l) fun O' o' m => by
    rw [ha]
    exact h O' o' m l
  have w277002 : x b ≠ 0 := fun e => by simp [e] at v
  obtain ⟨j₁, w465623⟩ := v121055 (r := fun j => φ (t' j)) w731930 (by
      have : Fintype.card κ = Fintype.card σ := by simpa using tb.cardinalMk_eq d.1
      have : 0 < Fintype.card σ := Fintype.card_pos_iff.2 ⟨i⟩
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      omega) fun j => by
      obtain ⟨l, e⟩ := hu j j.2
      refine IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero fun n => ((z _).1 n).ne (by rw [ha, v])) (al b) ?_
      rw [← map_mul, show a b * w j = a l from inj (by rw [map_mul, ha, ha, hw, ← e, mul_comm, div_mul_div_cancel₀ w277002])]
      exact al l
  obtain ⟨q, w087246, w105579⟩ := w755245 (r := fun j => φ (t' j)) w465623
  refine ⟨j₁, fun Q n => ?_, q, w087246, fun p l => w105579 p ((comp_aeval_apply t' φ p).symm.trans ((z _).2 (by rwa [comp_aeval_apply])))⟩
  rw [← comp_aeval_apply (fun j : {j // j ≠ j₁} => t' j) ψ]
  exact ((O.valuation_le_one_iff _).2 ((mem _).2 ⟨_, rfl⟩)).eq_of_not_lt fun l =>
    n (w465623.eq_zero_of_aeval_eq_zero _ ((comp_aeval_apply (fun j : {j // j ≠ j₁} => t' j) φ Q).symm.trans ((z _).2 l)))

theorem top (w269440 : w866873) (fg : v021549 k K) (x1 : 1 ∈ range x) (tb : IsTranscendenceBasis k y) (e : ∀ O, Over k O → ht x O = ht y O)
    (w277002 : x b ≠ 0) (w726451 : ∀ l, x l / x b ∈ O) (d : w220459 k O u i) (hu : ∀ j ≠ i, u j ∈ range fun l => x l / x b) {A : Type}
    {p : A → MvPolynomial κ k} (pr : ∀ q, (∀ α, q ∣ p α) → IsUnit q) {α : A} (p0 : p α ≠ 0) :
    ∃ β, ht y O ^ (p α).totalDegree ≤ O.valuation (aeval y (p β)) := by
  classical
  have o := (w269440 k K fg σ O u i d).1.2
  have w515956 : ∀ (O : ValuationSubring K) (a c : K), c ≠ 0 → (a / c ∈ O ↔ O.valuation a ≤ O.valuation c) := fun O a c n => by
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ (O.valuation.pos_iff.2 n)]
  have lx : ∀ O, Over k O → ∀ l, O.valuation (x l) ≤ ht y O := fun O o l =>
    (le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ l))).trans (e O o).le
  have ly : ∀ j, O.valuation (y j) ≤ ht y O := fun j =>
    le_max_of_le_right (Finset.le_sup (f := fun i => O.valuation (y i)) (Finset.mem_univ j))
  have vb : O.valuation (x b) = ht y O := (lx O o b).antisymm ((e O o).ge.trans (max_le (by
    obtain ⟨l, q⟩ := x1
    rw [← O.valuation.map_one, ← q]
    exact (w515956 O _ _ w277002).1 (w726451 l)) (Finset.sup_le fun l _ => (w515956 O _ _ w277002).1 (w726451 l))))
  rcases (show 1 ≤ ht y O from le_max_left _ _).eq_or_lt with h1 | h1
  · obtain ⟨-, -, q, w087246, w105579⟩ := v537254 w269440 fg tb d hu (t := y) (Y := 1) (fun j => (O.valuation_le_one_iff _).1 ((ly j).trans h1.ge))
      (by rw [div_one, vb, h1]) fun O o m l => (w515956 O _ _ one_ne_zero).2 ((lx O o l).trans (max_le O.valuation.map_one.ge
        (Finset.sup_le fun j _ => ((O.valuation_le_one_iff _).2 (m j)).trans O.valuation.map_one.ge)))
    rw [← h1, one_pow]
    exact by_contra fun n => w087246 (pr q fun β => w105579 _ (lt_of_not_ge fun l => n ⟨β, l⟩))
  · obtain ⟨j, -, -⟩ := Finset.lt_sup_iff.1 ((lt_max_iff.1 h1).resolve_left (lt_irrefl _))
    obtain ⟨j₀, -, s⟩ := Finset.exists_mem_eq_sup _ ⟨j, Finset.mem_univ j⟩ fun j => O.valuation (y j)
    have h2 : O.valuation (y j₀) = ht y O := s.symm.trans (max_eq_right ((lt_max_iff.1 h1).resolve_left (lt_irrefl _)).le).symm
    have w253539 := tb.1.ne_zero j₀
    obtain ⟨j₁, a, -⟩ := v537254 w269440 fg tb d hu (t := fun j => (if j = j₀ then 1 else y j) / y j₀) (Y := y j₀)
      (fun j => (w515956 O _ _ w253539).2 (by
        split_ifs
        exacts [O.valuation.map_one.le.trans (h1.le.trans h2.ge), (ly j).trans h2.ge]))
      (by rw [map_div₀, vb, h2, div_self (zero_lt_one.trans h1).ne']) fun O o m l => (w515956 O _ _ w253539).2 ((lx O o l).trans
        (max_le (by simpa using (w515956 O _ _ w253539).1 (m j₀)) (Finset.sup_le fun j _ => by
          by_cases n : j = j₀
          · rw [n]
          · simpa [n] using (w515956 O _ _ w253539).1 (m j))))
    obtain rfl : j₀ = j₁ := by_contra fun n => by
      have := a (X ⟨j₀, n⟩) (X_ne_zero _)
      rw [aeval_X, ite_eq_left rfl, one_div, map_inv₀, inv_eq_one, h2] at this
      exact h1.ne' this
    refine ⟨α, (v467638 o tb.1 h1 h2 (fun Q n => Eq.trans (congrArg (fun z => O.valuation (aeval z Q)) (funext fun j => ?_)) (a Q n)) p0).ge⟩
    rw [ite_eq_right j.2]

end w258468.w864412

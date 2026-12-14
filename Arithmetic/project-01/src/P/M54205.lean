import P.M70985
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.W
open MvPolynomial IntermediateField E291425 w901613.w546555
open w955610 (v343061 v159054 w001567)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]
variable {x y : Fin 3 → Ω} {f : v838904 κ 2} {q q' A : w704041 Ω 2} {b : ℕ} {s : Set Ω} {u : Ω}

theorem v138830 {G G' : w704041 Ω 2} (d : G ∣ G') (e : eval y G = 0) : eval y G' = 0 := zero_dvd_iff.1 (e ▸ _root_.map_dvd (eval y) d)
theorem w375778 {G : w704041 Ω 2} (h : G ≠ 0) : {a : Associates (w704041 Ω 2) | a ∣ Associates.mk G}.Finite := by
  haveI := UniqueFactorizationMonoid.fintypeSubtypeDvd _ (Associates.mk_ne_zero.2 h)
  exact Finite.of_fintype {a // a ∣ Associates.mk G}
theorem w692125 (σ τ : Ω →ₐ[κ] Ω) (q : w704041 Ω 2) : v182749 σ (v182749 τ q) = v182749 (σ * τ) q := MvPolynomial.map_map _ _ _
theorem w931455 (σ : Ω →ₐ[κ] Ω) (q : w704041 Ω 2) (α β) : (v182749 σ q).coeff α / (v182749 σ q).coeff β = σ (q.coeff α / q.coeff β) := by
  rw [coeff_map, coeff_map, map_div₀]; rfl
theorem w673381.v375454 (h : w673381 κ s A) (σ : Ω →ₐ[κ] Ω) (e : ∀ a ∈ s, σ a = a) : Associated (v182749 σ A) A := by
  obtain ⟨c, c0, d⟩ := h σ e
  exact d ▸ associated_unit_mul_left _ _ (c0.isUnit.map C)
theorem w673381.up (h : w673381 κ s A) (f : v838904 κ 2) : w673381 κ s (up Ω f A) := fun σ e => (h σ e).imp fun c h =>
  ⟨h.1, by rw [w413191, h.2, map_mul, algHom_C, algebraMap_eq]⟩
theorem w307459 (s : Set Ω) (A : w704041 κ 2) : w673381 κ s (MvPolynomial.map (algebraMap κ Ω) A) := fun σ _ =>
  ⟨1, one_ne_zero, by rw [MvPolynomial.map_map, AlgHom.comp_algebraMap, map_one, one_mul]⟩
theorem w169061 (σ : Ω →ₐ[κ] Ω) (f : v838904 κ 2) (y : Fin 3 → Ω) : σ ∘ f.v987712 y = f.v987712 (σ ∘ y) :=
  funext fun _ => comp_aeval_apply _ _ _
theorem w426285 (σ : Ω →ₐ[κ] Ω) {a : Ω} (h : a ∈ v510590 κ {u}) : σ a ∈ v510590 κ {σ u} := by
  rw [w571802, ← Set.image_singleton, ← adjoin_map]
  exact (w571802.1 h).ringHom_of_comp_eq (equivMap _ σ) σ (equivMap _ σ).injective (by ext; rfl)
theorem w478295 (σ : Ω →ₐ[κ] Ω) (h : v325187 q ⊆ v510590 κ {u}) : v325187 (v182749 σ q) ⊆ v510590 κ {σ u} := by
  rintro _ ⟨α, β, rfl⟩
  rw [w931455]
  exact w426285 σ (h ⟨α, β, rfl⟩)
theorem w208131 (q : w704041 Ω 2) : (v325187 q).Finite := by
  classical
  have h : ∀ α, q.coeff α ∈ insert 0 (q.coeffs : Set Ω) := fun α => (em _).imp_right (coeff_mem_coeffs α)
  exact ((q.coeffs.finite_toSet.insert 0).image2 (· / ·) (q.coeffs.finite_toSet.insert 0)).subset
    fun _ ⟨α, β, e⟩ => ⟨_, h α, _, h β, e.symm⟩
theorem w173230 (h : AlgebraicIndependent κ x) : x 0 ∉ v510590 κ (v343061 x) := fun c => by
  have n := (w551701.w671779 h).v164908 0
  have := (Matroid.Indep.encard_le_eRk_of_subset (M := AlgebraicIndependent.matroid κ Ω) h.to_subtype_range (by
    rintro _ ⟨i, rfl⟩
    exact w799273 (w452341 n) (mul_div_cancel₀ (x i) n ▸ w571802.2 ((w571802.1 c).mul (w571802.1 (w509514 _ ⟨i, 0, rfl⟩)))))).trans
    ((Matroid.eRk_closure_eq _ _).trans_le ((Matroid.eRk_le_encard _ _).trans (Set.encard_insert_le _ _)))
  rw [h.injective.encard_range, Set.encard_singleton, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
  exact absurd this (by decide)
theorem v975481 {M : Type} [Field M] [Algebra M Ω] {t : Ω} (ht : Transcendental M t) (y : Fin 3 → M) (P : w704041 M 2)
    (h : aeval (t • algebraMap M Ω ∘ y) P = 0) (n : ℕ) : eval y (homogeneousComponent n P) = 0 := by
  rw [← w231890, ← Polynomial.coeff_map, _root_.transcendental_iff.1 ht ((w572849 P).map (eval y)), Polynomial.coeff_zero]
  rw [← h]
  clear h
  induction P using MvPolynomial.induction_on with
  | C a => simp [w572849]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, Polynomial.map_mul, hp]; simp [w572849]; exact .inl (mul_comm _ _)
theorem w565250 {H T : Type} (c : H → T) (fin : (Set.range c).Finite) (θ : H → H) (h : ∀ a b, c (θ a) = c (θ b) → c a = c b)
    (b : H) : ∃ a, c (θ a) = c b := by
  haveI := fin.to_subtype
  obtain ⟨a, e⟩ := Finite.surjective_of_injective (f := fun t : Set.range c => ⟨c (θ t.2.choose), _, rfl⟩) (fun t t' e =>
    Subtype.ext (t.2.choose_spec.symm.trans ((h _ _ (congrArg Subtype.val e)).trans t'.2.choose_spec))) ⟨_, b, rfl⟩
  exact ⟨_, congrArg Subtype.val e⟩

variable [CharZero κ] [IsAlgClosed Ω]
theorem v236714 {G : w704041 Ω 2} (h : G ≠ 0) (d : ∀ σ : Ω →ₐ[κ] Ω, Function.Bijective σ → (∀ a ∈ s, σ a = a) → v182749 σ q ∣ G) :
    v325187 q ⊆ v510590 κ s := by
  rintro _ ⟨α, β, rfl⟩
  refine w571802.2 (w611619 (((w375778 h).image fun a => (Quot.out a).coeff α / (Quot.out a).coeff β).subset ?_))
  rintro _ ⟨σ, rfl⟩
  exact ⟨_, Associates.mk_dvd_mk.2 (d (σ.restrictScalars κ).toAlgHom σ.bijective fun c hc => σ.commutes ⟨c, subset_adjoin _ _ hc⟩),
    (w623698 (Associates.mk_eq_mk_iff_associated.1 (Quot.out_eq _).symm) α β).trans (w931455 _ q α β)⟩
theorem w377413 (hq : Prime q) (h : w042895 q) (hA : w042895 A) (hs : w673381 κ s q) (hs' : w673381 κ s A) (e : eval y q = 0) (e' : eval y A = 0)
    (n : ¬ v343061 y ⊆ v510590 κ s) : q ∣ A := by_contra fun c => n (w067924 s h hA (hq.irreducible.isRelPrime_iff_not_dvd.2 c) hs hs' e e')
omit [CharZero κ] in
theorem v532100 (hq : Prime q) (h : w042895 q) {t : Ω} (ht : t ∉ v510590 κ s) : ∃ y, eval y q = 0 ∧ ¬ v343061 y ⊆ v510590 κ s := by
  have d : 0 < q.totalDegree := Nat.pos_of_ne_zero fun e => hq.not_unit (by
    rw [totalDegree_eq_zero_iff_eq_C.1 e] at hq ⊢
    exact (Ne.isUnit fun c => hq.ne_zero (by rw [c, map_zero])).map C)
  have l : ((∑ i : Fin 3, C (t ^ i.1) * X i : w704041 Ω 2) ^ q.totalDegree).IsHomogeneous q.totalDegree := by
    simpa only [one_mul] using (IsHomogeneous.sum Finset.univ _ _ fun (i : Fin 3) _ => (isHomogeneous_X Ω i).C_mul (t ^ i.1)).pow q.totalDegree
  by_contra! c
  generalize hp : (∑ i : Fin 3, C (t ^ i.1) * X i : w704041 Ω 2) ^ q.totalDegree = p at l
  refine absurd (X_injective (v838904.w338841 ⟨![q, p, p], _, d, fun i => by fin_cases i; exacts [h.2, l, l], fun y e =>
    funext fun j => by_contra fun n => ht (w799273 (c y (e 0)) (w571802.2 ⟨∑ i : Fin 3, Polynomial.monomial i.1
      ⟨y i / y j, subset_adjoin _ _ ⟨i, j, rfl⟩⟩, fun z => n ?_, ?_⟩))⟩
    ((bind₁_X_right ![q, p, p] 1).trans (bind₁_X_right ![q, p, p] 2).symm))) (show (1 : Fin 3) ≠ 2 by decide)
  · simpa [Polynomial.coeff_monomial, Fin.val_inj, Subtype.ext_iff] using congrArg (·.coeff j.1) z
  · have := pow_eq_zero_iff d.ne' |>.1 ((map_pow _ _ _).symm.trans ((congrArg (eval y) hp).trans (e 1)))
    simp only [map_sum, map_mul, eval_C, eval_X, Polynomial.aeval_monomial] at this ⊢
    rw [← zero_div (y j), ← this, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans (mul_div_assoc _ _ _).symm
variable [IsAlgClosed κ]
omit [CharZero κ] [IsAlgClosed Ω] in
theorem const (h : w042895 q) (c : v325187 q ⊆ v510590 κ ∅) : ∃ A : w704041 κ 2, w042895 A ∧ Associated (MvPolynomial.map (algebraMap κ Ω) A) q := by
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 h.1
  obtain ⟨A, e⟩ : C (q.coeff β)⁻¹ * q ∈ Set.range (MvPolynomial.map (algebraMap κ Ω)) := mem_range_map_iff_coeffs_subset.2 fun a ha => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 ha
    rw [coeff_C_mul, ← div_eq_inv_mul]
    exact minpoly.mem_range_of_degree_eq_one κ _ (IsAlgClosed.degree_eq_one_of_irreducible κ
      (minpoly.irreducible (w654703.1 (c ⟨α, β, rfl⟩)).isIntegral))
  have a : Associated (MvPolynomial.map (algebraMap κ Ω) A) q := e ▸ associated_unit_mul_left _ _ ((inv_ne_zero hβ).isUnit.map C)
  exact ⟨A, (w042895.w647353 (.of_map (algebraMap κ Ω).injective (h.v873494 a.dvd).2) fun z =>
    a.ne_zero_iff.2 h.1 (by rw [z, map_zero])).1, a⟩
omit [IsAlgClosed κ] in
theorem w229559 (hq : Prime q) (h : w042895 q) (c : ¬ v325187 q ⊆ v510590 κ ∅) (e : eval y q = 0) (n : ¬ v343061 y ⊆ v510590 κ (v325187 q)) : w551701 κ y :=
  fun A a z => c (v236714 (w096168 _ a).1.1 fun σ _ k => (_root_.map_dvd (v182749 σ) (w377413 hq h (w096168 _ a).1 (w299628 h.1 subset_rfl)
    (w307459 _ A) e ((eval_map _ _ _).trans z) n)).trans ((w307459 ∅ A).v375454 σ k).dvd)
theorem w466165 (h : w551701 κ x) {p p' : w704041 Ω 2} (hp : Prime p) (hp' : Prime p') (e : eval x p = 0) (e' : eval x p' = 0) (hq : Prime q)
    (w733864 : w042895 q) (hu : v325187 q ⊆ v510590 κ {u}) (d : p ∣ up Ω f q) (d' : p' ∣ up Ω f q) : Associated p p' := by_contra fun n => by
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap κ Ω).injective
  obtain ⟨r, hr⟩ := (hp.irreducible.isRelPrime_iff_not_dvd.2 fun c => n (hp.associated_of_dvd hp' c)).mul_dvd d d'
  obtain ⟨c, hc⟩ := w006135 hq hq.squarefree dvd_rfl
  have j := h.v511422 f
  rw [v838904.v511422, RingHom.map_det] at j
  have g := Matrix.eq_zero_of_vecMul_eq_zero j (v := fun i => eval (f.v987712 x) (pderiv i q)) (funext fun i => by
    have := congrArg (eval x) ((w910061 Ω f).w434092 q i)
    rw [show (w910061 Ω f).pull = up Ω f from rfl, hr] at this
    simpa [e, e', w051246, Matrix.vecMul, dotProduct, Derivation.leibniz] using this.symm)
  exact hc (w377413 (s := v325187 q) hq w733864 (w042895.w647353 w733864.2.pderiv fun z => hc (z ▸ dvd_zero q)).1 (w299628 w733864.1 subset_rfl)
    (fun σ k => (w270837 σ w733864.1 k).imp fun c h => ⟨h.1, by rw [← pderiv_map, h.2, pderiv_C_mul]⟩)
    (w051246 f x q ▸ v138830 d e) (congrFun g c) fun k => (h.v987712 f).w042234 u (k.trans (w799273 hu)))

theorem w025573 (d2 : 2 ≤ f.d) (h : w551701 κ x) (m : v251885 f b q) (e : eval x q = 0) : v325187 q ⊆ v510590 κ (v343061 x) := by
  obtain ⟨G, w586492, g⟩ := w152851 d2 b (h.smul (inv_ne_zero (h.v164908 0)))
  refine v236714 w586492 fun σ a k => g _ (w880028 a m) ?_
  rw [show (x 0)⁻¹ • x = σ ∘ ((x 0)⁻¹ • x) from funext fun i => (k _ ⟨i, 0, (div_eq_inv_mul _ _).symm⟩).symm, w037886,
    show eval ((x 0)⁻¹ • x) q = 0 from (w399216 m.2.1.2 _ _).trans (mul_eq_zero_of_right _ e), map_zero]
omit [CharZero κ] [IsAlgClosed Ω] in
theorem w711479 (h : w551701 κ x) (w733864 : w042895 q) (e : eval x q = 0) : ¬ v325187 q ⊆ v510590 κ ∅ := fun c =>
  (const w733864 c).elim fun A a => h A a.1 ((eval_map _ _ _).symm.trans (v138830 a.2.symm.dvd e))
theorem w770721 (d2 : 2 ≤ f.d) (h : AlgebraicIndependent κ x) (m : v251885 f b q) (e : eval x q = 0) :
    ∃ u ∈ v325187 q, u ∉ v510590 κ ∅ ∧ v325187 q ⊆ v510590 κ {u} := by
  have n := w711479 (.w671779 h) m.2.1 e
  obtain ⟨u, u1, w780697⟩ := Set.not_subset.1 n
  refine ⟨u, u1, w780697, fun d hd => by_contra fun c => ?_⟩
  obtain ⟨y, w223984, y2⟩ := v532100 m.1 m.2.1 fun k => w173230 h (w799273 (w025573 d2 (.w671779 h) m e) k)
  have p := w229559 m.1 m.2.1 n w223984 y2
  have w := (w025573 d2 p m w223984).trans (w799273 (w452341 (p.v164908 0)))
  exact y2 fun a ha => w799273 (Set.pair_subset (w509514 _ hd) (w509514 _ u1))
    (v224196 w780697 c (Set.insert_subset (w452341 (p.v164908 0) ha) (Set.pair_subset (w hd) (w u1))))
theorem v959090 (w292559 : w811773) (hq : Prime q) (hq' : Prime q') (d : q ∣ up Ω f q') : v325187 q' ⊆ adjoin κ (v325187 q) := by
  rintro _ ⟨α, β, rfl⟩
  obtain ⟨p, p1, -, p2⟩ := (w292559.1 Ω 2 (w910061 Ω f)).1 q hq
  obtain ⟨c, hc⟩ := v062926 (κ := adjoin κ (v325187 q)) (a := q'.coeff α / q'.coeff β) fun σ =>
    (w931455 (σ.restrictScalars κ).toAlgHom q' α β).symm.trans (w623698 ((p1.associated_of_dvd hq' ((p2 _).1 d)).symm.trans
      (p1.associated_of_dvd (w791486 σ.bijective hq') ((p2 _).1 (((w299628 hq.ne_zero subset_rfl).v375454 _ fun c hc =>
        σ.commutes ⟨c, subset_adjoin _ _ hc⟩).symm.dvd.trans ((_root_.map_dvd _ d).trans (w413191 _ f q').dvd))))) α β)
  exact hc ▸ c.2

theorem w358749 (w292559 : w811773) (d2 : 2 ≤ f.d) (b : ℕ) (h : AlgebraicIndependent κ x) {φ : Ω →ₐ[κ] Ω} (hφ : φ ∘ x = f.v987712 x)
    (bi : Function.Bijective φ) : ∃ l, 0 < l ∧ ∀ q, v251885 f b q → eval x q = 0 → q ∣ up Ω (f.pow l) (v182749 (φ ^ l) q) := by
  obtain ⟨G, w586492, g⟩ := w152851 d2 b (.w671779 h)
  have ex : ∀ q, v251885 f b q → eval x q = 0 → ∃ q', (v251885 f b q' ∧ eval x q' = 0) ∧ q ∣ up Ω f (v182749 φ q') := fun q m e => by
    obtain ⟨p, p1, w042049, p2⟩ := (w292559.1 Ω 2 (w910061 Ω f)).1 q m.1
    have k : v182749 φ (v182749 (AlgEquiv.ofBijective φ bi).symm.toAlgHom p) = p :=
      MvPolynomial.ext _ _ fun α => by rw [coeff_map, coeff_map]; exact (AlgEquiv.ofBijective φ bi).apply_symm_apply _
    have d : q ∣ up Ω f p := (p2 p).2 dvd_rfl
    refine ⟨_, ⟨w880028 (AlgEquiv.ofBijective φ bi).symm.bijective ⟨p1, w042049 m.2.1, fun i => (m.2.2 (1 + i)).imp fun r a =>
      ⟨a.1, a.2.1, (p2 _).1 (a.2.2.trans (by rw [v838904.v655958, w832352, v838904.v400021]; exact dvd_rfl))⟩⟩, bi.1 ?_⟩, k.symm ▸ d⟩
    rw [← w037886, k, hφ, ← w051246, v138830 d e, map_zero]
  let S := {a : Associates (w704041 Ω 2) // ∃ q, (v251885 f b q ∧ eval x q = 0) ∧ Associates.mk q = a}
  haveI : Finite S := (w375778 w586492).subset (by rintro _ ⟨q, m, rfl⟩; exact Associates.mk_dvd_mk.2 (g q m.1 m.2))
  choose r r1 r2 using fun a : S => a.2
  have T : ∀ a : S, ∃ a' : S, r a ∣ up Ω f (v182749 φ (r a')) := fun a => (ex _ (r1 a).1 (r1 a).2).elim fun q' k =>
    ⟨⟨_, q', k.1, rfl⟩, k.2.trans (_root_.map_dvd _ (_root_.map_dvd _ (Associates.mk_eq_mk_iff_associated.1 (r2 ⟨_, q', k.1, rfl⟩).symm).dvd))⟩
  choose T hT using T
  have inj : Function.Injective T := fun a a' e => by
    have m := w880028 bi (r1 (T a)).1
    obtain ⟨u, -, -, hu⟩ := w770721 d2 (h.map' bi.1) m (by rw [w037886, (r1 _).2, map_zero])
    exact Subtype.ext ((r2 a).symm.trans ((Associates.mk_eq_mk_iff_associated.2 (w466165 (.w671779 h) (r1 a).1.1 (r1 a').1.1
      (r1 a).2 (r1 a').2 m.1 m.2.1 hu (hT a) (e ▸ hT a'))).trans (r2 a')))
  obtain ⟨e, he⟩ : ∃ e : Equiv.Perm S, ∀ a, e a = T a := ⟨.ofBijective T (Finite.injective_iff_bijective.1 inj), fun _ => rfl⟩
  have it : ∀ n a, r a ∣ up Ω (f.pow n) (v182749 (φ ^ n) (r ((e ^ n) a))) := fun n a => by
    induction n with
    | zero => rw [w972818, pow_zero, pow_zero]; exact (MvPolynomial.map_id _).symm.dvd
    | succ n ih =>
      rw [v838904.pow, w832352, pow_succ, ← w692125, ← w413191, pow_succ', Equiv.Perm.mul_apply, he]
      exact ih.trans (_root_.map_dvd _ (_root_.map_dvd _ (hT _)))
  refine ⟨orderOf e, orderOf_pos e, fun q m z => ?_⟩
  have a := Associates.mk_eq_mk_iff_associated.1 (r2 ⟨_, q, ⟨m, z⟩, rfl⟩)
  have := it (orderOf e) ⟨_, q, ⟨m, z⟩, rfl⟩
  rw [pow_orderOf_eq_one] at this
  exact a.symm.dvd.trans (this.trans (_root_.map_dvd _ (_root_.map_dvd _ a.dvd)))
omit [IsAlgClosed κ] [CharZero κ] [IsAlgClosed Ω] in
theorem w859426 {φ : Ω →ₐ[κ] Ω} (bi : Function.Bijective φ) (l : ℕ) : Function.Bijective (φ ^ l : Ω →ₐ[κ] Ω) :=
  AlgHom.coe_pow φ l ▸ bi.iterate l

theorem pull (h : AlgebraicIndependent κ x) {φ : Ω →ₐ[κ] Ω} (hφ : φ ∘ x = f.v987712 x) (bi : Function.Bijective φ) (hq : Prime q)
    (w733864 : w042895 q) (e : eval x q = 0) (hu : v325187 q ⊆ v510590 κ {u}) (al : v325187 q ⊆ v510590 κ (Set.range x)) (d : q ∣ up Ω f (v182749 φ q))
    (hy : f.v987712 y = f.v987712 x) : ∃ σ : Ω ≃ₐ[κ] Ω, σ ∘ x = y ∧ ∀ c ∈ v325187 q, σ (φ c) = φ c := by
  obtain ⟨Φ, rfl⟩ : ∃ Φ : Ω ≃ₐ[κ] Ω, φ = Φ.toAlgHom := ⟨.ofBijective φ bi, rfl⟩
  obtain ⟨τ, hτ⟩ := w955610.D.v905798 (k := κ) (y := x) (y' := y) (((RingHom.injective_iff_ker_eq_bot _).1 h).trans
    (eq_bot_iff.2 fun P hP => by_contra fun n => by
      obtain ⟨p, p1, p2⟩ := f.w979025 P
      refine Ideal.comap_ne_bot_of_root_mem n hP p1.ne_zero p2 (eq_bot_iff.2 fun A a => ?_)
      exact (map_eq_zero_iff _ (h.map' bi.1)).1 (by rw [hφ, ← hy, ← f.w506261]; exact a)).symm)
  haveI := (w208131 q).to_subtype
  obtain ⟨σ, hσ⟩ := w565250 (H := {σ : Ω ≃ₐ[κ] Ω // σ ∘ x = x}) (fun σ (c : v325187 q) => σ.1 c)
    ((Set.Finite.pi' fun c : v325187 q => Polynomial.rootSet_finite (minpoly (adjoin κ (Set.range x)) c.1) Ω).subset (by
      rintro _ ⟨σ, rfl⟩ c
      refine (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (w571802.1 (al c.2)).isIntegral)).2 ?_
      exact (Polynomial.aeval_algHom_apply (⟨σ.1.toAlgHom.toRingHom, fun a => (adjoin_le_iff (T := fixedField (MulAction.stabilizer _ x))).2
        (by rintro _ ⟨i, rfl⟩ g; exact congrFun g.2 i) a.2 ⟨σ.1, σ.2⟩⟩ : Ω →ₐ[adjoin κ (Set.range x)] Ω) c.1 _).trans
        (by rw [minpoly.aeval, map_zero])))
    (fun σ => ⟨Φ⁻¹ * (τ * (σ.1 * Φ)), funext fun i => Φ.symm_apply_eq.2 (by
      have := w169061 (τ * σ.1).toAlgHom f x
      rw [show (τ * σ.1).toAlgHom ∘ x = y from (congrArg (τ ∘ ·) σ.2).trans hτ, hy, ← hφ] at this
      exact congrFun this i)⟩) (fun a b k => funext fun ⟨_, α, β, rfl⟩ => by
      have w456038 : ∀ c ∈ v325187 (v182749 Φ.toAlgHom q), (a.1⁻¹ * b.1).toAlgHom c = c := by
        rintro _ ⟨α, β, rfl⟩
        rw [w931455]
        exact a.1.symm_apply_eq.2 (τ.injective (Φ⁻¹.injective (congrFun k ⟨_, α, β, rfl⟩))).symm
      have w475049 : (a.1⁻¹ * b.1).toAlgHom ∘ x = x := funext fun i => a.1.symm_apply_eq.2 ((congrFun b.2 i).trans (congrFun a.2 i).symm)
      have p := w791486 bi hq
      have := w623698 (w466165 (u := Φ u) (.w671779 h) hq (w791486 (σ := (a.1⁻¹ * b.1).toAlgHom) (a.1⁻¹ * b.1).bijective hq) e
        (by have := w037886 (a.1⁻¹ * b.1).toAlgHom x q; rwa [w475049, e, map_zero] at this) p (w096168 _ w733864).1
        (w478295 Φ.toAlgHom hu) d
        ((_root_.map_dvd _ d).trans (((w299628 p.ne_zero subset_rfl).up f).v375454 _ w456038).dvd)) α β
      rw [w931455] at this
      exact (a.1.symm_apply_eq.1 this).symm) ⟨1, rfl⟩
  exact ⟨τ * σ.1, (congrArg (τ ∘ ·) σ.2).trans hτ, fun c hc => Φ.symm_apply_eq.1 (congrFun hσ ⟨c, hc⟩)⟩

omit [CharZero κ] in
theorem w415293 {φ : Ω →ₐ[κ] Ω} (h : w885523.Lift f.F x φ) : Function.Bijective φ := ⟨φ.injective, fun a => by
  haveI : IsAlgClosed φ.fieldRange := .of_ringEquiv Ω _ (AlgEquiv.ofInjectiveField φ).toRingEquiv
  have k : a ∈ v510590 κ φ.fieldRange := w799273 (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨p, p1, p2⟩ := f.w979025 (X i)
    refine w571802.2 (IsIntegral.isAlgebraic ⟨p.map (aeval fun j => (⟨φ (x j), subset_adjoin _ _ ⟨_, rfl⟩⟩ :
      adjoin κ (φ.fieldRange : Set Ω))).toRingHom, p1.map _, ?_⟩)
    have := congrArg (aeval x).toRingHom p2
    rw [Polynomial.hom_eval₂, map_zero] at this
    rw [Polynomial.eval₂_map, ← this]
    congr 1
    · refine ringHom_ext (fun c => ?_) fun j => ?_
      · exact (congrArg (algebraMap (adjoin κ (φ.fieldRange : Set Ω)) Ω) (aeval_C _ c)).trans (((aeval x).comp f.pull).commutes c).symm
      · exact (congrArg (algebraMap (adjoin κ (φ.fieldRange : Set Ω)) Ω) (aeval_X _ j)).trans ((h.app j).trans (congrArg (aeval x) (bind₁_X_right _ j)).symm)
    · exact (aeval_X _ _).symm) (w571802.2 (h.alg a))
  rw [w571802, adjoin_self] at k
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ _
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible k.isIntegral))
  exact c.2⟩

theorem w411210 : w141020 := fun w292559 _ _ _ _ _ _ _ _ _ _ d b _ h => ⟨fun _ m e => ⟨fun _ c => w571802.1 (w025573 d (.w671779 h) m e c),
  w221738.2 ((w770721 d h m e).imp fun _ k => ⟨subset_adjoin _ _ k.1, mt w654703.2 k.2.1, k.2.2⟩)⟩,
  fun _ a bi => (w358749 w292559 d b h (funext a) bi).imp fun l k => ⟨k.1, fun q m e => ⟨k.2 q m e, fun _ ⟨α, β, c⟩ =>
    v959090 w292559 m.1 (w791486 (w859426 bi l) m.1) (k.2 q m e) ⟨α, β, c ▸ (w931455 _ q α β).symm⟩⟩⟩⟩
theorem w195469 : w116636 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h hq w733864 e t d _ hy => (w221738.1 t).elim fun _ k =>
  pull h.ind (funext h.app) (w415293 h) hq w733864 e k.2.2 (fun c _ => w571802.2 (h.alg c)) d hy

end
end w901613.W

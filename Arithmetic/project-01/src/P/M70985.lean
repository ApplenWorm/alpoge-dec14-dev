import P.M73263
import P.M08591
import P.M66688
import P.M70029
import P.M55674
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.W
open MvPolynomial IntermediateField E291425 w901613.w546555
open w955610 (v343061 v159054 w001567)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]

abbrev v510590 (κ : Type) [Field κ] [Algebra κ Ω] (s : Set Ω) : Set Ω := (AlgebraicIndependent.matroid κ Ω).closure s
theorem w571802 {s : Set Ω} {a : Ω} : a ∈ v510590 κ s ↔ IsAlgebraic (adjoin κ s) a := by
  rw [isAlgebraic_adjoin_iff, v510590, AlgebraicIndependent.matroid_closure_eq]; rfl
theorem w799273 {s t : Set Ω} (h : s ⊆ v510590 κ t) : v510590 κ s ⊆ v510590 κ t := Matroid.closure_subset_closure_of_subset_closure h
theorem w365601 {s : Set Ω} {a : Ω} (h : a ∈ adjoin κ s) : a ∈ v510590 κ s := w571802.2 (isAlgebraic_algebraMap (⟨a, h⟩ : adjoin κ s))
theorem w509514 (s : Set Ω) : s ⊆ v510590 κ s := fun _ h => w365601 (subset_adjoin _ _ h)
theorem w654703 {a : Ω} : a ∈ v510590 κ ∅ ↔ IsAlgebraic κ a := by
  rw [w571802, adjoin_empty]
  exact ⟨fun h => h.restrictScalars κ, fun h => h.tower_top _⟩
theorem v224196 {a b c d e : Ω} (hc : c ∉ v510590 κ ∅) (hd : d ∉ v510590 κ {c}) (h : {e, d, c} ⊆ v510590 κ {a, b}) : e ∈ v510590 κ {d, c} :=
  by_contra fun n => by
    have := ((Matroid.eRk_mono _ h).trans_eq (Matroid.eRk_closure_eq _ _)).trans ((Matroid.eRk_le_encard _ _).trans
      (Set.encard_insert_le _ _))
    rw [Matroid.eRk_insert_eq_add_one ⟨Set.mem_univ _, n⟩, Matroid.eRk_insert_eq_add_one ⟨Set.mem_univ _, hd⟩,
      ← insert_empty_eq c, Matroid.eRk_insert_eq_add_one ⟨Set.mem_univ _, hc⟩, Matroid.eRk_empty, Set.encard_singleton] at this
    exact absurd this (by decide)
theorem w221738 {s : Set Ω} : v159054 κ s = 1 ↔ ∃ u ∈ adjoin κ s, Transcendental κ u ∧ s ⊆ v510590 κ {u} := by
  have k : ∀ u a : adjoin κ s, IsAlgebraic (Algebra.adjoin κ (Set.range fun _ : Unit => u)) a ↔ a.1 ∈ v510590 κ {u.1} := fun u a => by
    have e := (Algebra.adjoin κ {u}).equivMapOfInjective (adjoin κ s).val Subtype.val_injective
    rw [w571802, isAlgebraic_adjoin_iff, Set.range_const, show Algebra.adjoin κ {u.1} = (Algebra.adjoin κ {u}).map (adjoin κ s).val by
      rw [AlgHom.map_adjoin, Set.image_singleton]; rfl]
    exact (isAlgebraic_ringHom_iff_of_comp_eq ((Algebra.adjoin κ {u}).equivMapOfInjective (adjoin κ s).val Subtype.val_injective)
      (adjoin κ s).val Subtype.val_injective (by ext; rfl)).symm
  have t : ∀ u : adjoin κ s, AlgebraicIndependent κ (fun _ : Unit => u) ↔ Transcendental κ u.1 := fun u =>
    algebraicIndependent_unique_type_iff.trans (transcendental_algebraMap_iff (A := Ω) Subtype.val_injective).symm
  constructor
  · intro h
    obtain ⟨ι, v, w573381⟩ := exists_isTranscendenceBasis' κ (adjoin κ s)
    obtain ⟨e⟩ := Cardinal.eq.1 ((w573381.cardinalMk_eq_trdeg.trans h).trans Cardinal.mk_unit.symm)
    have w := (isTranscendenceBasis_equiv e.symm).2 w573381
    exact ⟨_, (v (e.symm ())).2, (t _).1 w.1, fun a ha => (k _ ⟨a, subset_adjoin _ _ ha⟩).1 (w.isAlgebraic.isAlgebraic _)⟩
  · rintro ⟨u, hu, h1, h2⟩
    exact ((((t ⟨u, hu⟩).2 h1).isTranscendenceBasis_iff_isAlgebraic.2
      ⟨fun a => (k _ a).2 (w799273 h2 (w365601 a.2))⟩).cardinalMk_eq_trdeg).symm.trans Cardinal.mk_unit

theorem conj [IsAlgClosed Ω] {a b : Ω} (h : ∀ p : Polynomial κ, Polynomial.aeval a p = 0 ↔ Polynomial.aeval b p = 0) :
    ∃ σ : Ω ≃ₐ[κ] Ω, σ a = b := by
  have e : ∀ (c : Ω) (P : MvPolynomial Unit κ), aeval (fun _ => c) P = Polynomial.aeval c (aeval (fun _ => Polynomial.X) P) :=
    fun c P => by rw [comp_aeval_apply]; simp
  exact (w955610.D.v905798 (y := fun _ : Unit => a) (y' := fun _ => b) (Ideal.ext fun P => by
    simp only [w001567, RingHom.mem_ker, e, h])).imp fun σ h => congrFun h ()
theorem w611619 [IsAlgClosed Ω] [CharZero κ] {a : Ω} (h : (Set.range fun σ : Ω ≃ₐ[κ] Ω => σ a).Finite) : IsAlgebraic κ a :=
  by_contra fun n => Set.infinite_range_of_injective (f := fun c : κ => a + algebraMap κ Ω c)
    (fun _ _ e => (algebraMap κ Ω).injective (add_left_cancel e)) (h.subset (by
      rintro _ ⟨c, rfl⟩
      have m : Transcendental κ (a + algebraMap κ Ω c) := fun e => n (by simpa using e.sub (isAlgebraic_algebraMap c))
      exact conj fun p => ⟨fun e => by simp [_root_.transcendental_iff.1 n p e], fun e => by simp [_root_.transcendental_iff.1 m p e]⟩))
theorem v062926 [IsAlgClosed Ω] [CharZero κ] {a : Ω} (h : ∀ σ : Ω ≃ₐ[κ] Ω, σ a = a) : a ∈ (algebraMap κ Ω).range := by
  classical
  have i := (w611619 ((Set.finite_singleton a).subset (by rintro _ ⟨σ, rfl⟩; exact h σ))).isIntegral
  refine minpoly.natDegree_eq_one_iff.1 (le_antisymm ?_ (minpoly.natDegree_pos i))
  rw [← Polynomial.card_rootSet_eq_natDegree (K := Ω) (minpoly.irreducible i).separable (IsAlgClosed.splits _)]
  have k : ∀ b : (minpoly κ a).rootSet Ω, b.1 = a := fun b => by
    have e := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible i) (Polynomial.aeval_eq_zero_of_mem_rootSet b.2) (minpoly.monic i)
    obtain ⟨σ, hσ⟩ := conj (κ := κ) (a := a) (b := b) fun p => by rw [← minpoly.dvd_iff, ← minpoly.dvd_iff, ← e]
    exact hσ.symm.trans (h σ)
  exact Fintype.card_le_one_iff.2 fun b c => Subtype.ext ((k b).trans (k c).symm)

variable (κ) in
def w551701 (x : Fin 3 → Ω) : Prop := ∀ A : w704041 κ 2, w042895 A → aeval x A ≠ 0
variable {x y : Fin 3 → Ω} {f : v838904 κ 2} {q q' A : w704041 Ω 2} {b : ℕ}
theorem w551701.w671779 (h : AlgebraicIndependent κ x) : w551701 κ x := fun _ a => (map_ne_zero_iff _ h).2 a.1
theorem w551701.v164908 (h : w551701 κ x) (i) : x i ≠ 0 := by simpa using h _ (w042895.w647353 (isHomogeneous_X κ i) (X_ne_zero i)).1
theorem w551701.smul (h : w551701 κ x) {c : Ω} (hc : c ≠ 0) : w551701 κ (c • x) := fun A a => by
  rw [w399216 a.2]; exact mul_ne_zero (pow_ne_zero _ hc) (h A a)
theorem w452341 (h : x 0 ≠ 0) : v343061 x ⊆ v510590 κ {x 1 / x 0, x 2 / x 0} := by
  have m : ∀ i, x i / x 0 ∈ adjoin κ {x 1 / x 0, x 2 / x 0} := fun i => by
    fin_cases i
    · exact (div_self h).symm ▸ one_mem _
    · exact subset_adjoin _ _ (.inl rfl)
    · exact subset_adjoin _ _ (.inr rfl)
  rintro _ ⟨i, j, rfl⟩
  exact w365601 (div_div_div_cancel_right₀ h (x i) (x j) ▸ div_mem (m i) (m j))
theorem w551701.w042234 (h : w551701 κ x) (u : Ω) : ¬ v343061 x ⊆ v510590 κ {u} := fun c => by
  have ind : AlgebraicIndependent κ fun i : Fin 2 => x i.succ / x 0 := algebraicIndependent_iff.2 fun P e => by
    obtain ⟨G, g1, g2⟩ := w926953 (rename Fin.succ P) 0 le_rfl
    have w586492 : G = 0 := by_contra fun n => h.smul (inv_ne_zero (h.v164908 0)) G (w042895.w647353 g1 n).1 (by
      rw [g2 _ _ (inv_mul_cancel₀ (h.v164908 0)), aeval_rename, ← e]
      exact congrArg (aeval · P) (funext fun i => (div_eq_inv_mul _ _).symm))
    have := g2 _ (Fin.cons 1 X : Fin 3 → MvPolynomial (Fin 2) κ) rfl
    rwa [w586492, map_zero, aeval_rename, show (Fin.cons 1 X : Fin 3 → MvPolynomial (Fin 2) κ) ∘ Fin.succ = X from rfl,
      aeval_X_left_apply, eq_comm] at this
  have := (Matroid.Indep.encard_le_eRk_of_subset (M := AlgebraicIndependent.matroid κ Ω) ind.to_subtype_range
    (by rintro _ ⟨i, rfl⟩; exact c ⟨_, _, rfl⟩)).trans ((Matroid.eRk_closure_eq _ _).trans_le (Matroid.eRk_le_encard _ _))
  rw [ind.injective.encard_range, Set.encard_singleton] at this
  simp at this
theorem w096168 {Ω' σ : Type} [Field Ω'] (j : Ω →+* Ω') {A : MvPolynomial σ Ω} (h : w042895 A) :
    w042895 (MvPolynomial.map j A) ∧ (MvPolynomial.map j A).totalDegree = A.totalDegree :=
  w042895.w647353 (h.2.map j) ((map_ne_zero_iff _ (map_injective j j.injective)).2 h.1)
abbrev v182749 (σ : Ω →ₐ[κ] Ω) : w704041 Ω 2 →+* w704041 Ω 2 := MvPolynomial.map (σ : Ω →+* Ω)
theorem w413191 (σ : Ω →ₐ[κ] Ω) (f : v838904 κ 2) (r : w704041 Ω 2) : v182749 σ (up Ω f r) = up Ω f (v182749 σ r) := by
  simp only [up, map_bind₁, MvPolynomial.map_map, AlgHom.comp_algebraMap]
theorem w791486 {σ : Ω →ₐ[κ] Ω} (hσ : Function.Bijective σ) (h : Prime q) : Prime (v182749 σ q) :=
  (MulEquiv.prime_iff (mapEquiv _ (RingEquiv.ofBijective (σ : Ω →+* Ω) hσ))).2 h
theorem w880028 {σ : Ω →ₐ[κ] Ω} (hσ : Function.Bijective σ) (h : v251885 f b q) : v251885 f b (v182749 σ q) :=
  ⟨w791486 hσ h.1, (w096168 _ h.2.1).1, fun i => (h.2.2 i).elim fun r ⟨a, c, d⟩ =>
    ⟨_, (w096168 _ a).1, (w096168 _ a).2.trans_le c, w413191 σ _ r ▸ _root_.map_dvd (v182749 σ) d⟩⟩
theorem w623698 (h : Associated q q') (α β) : q'.coeff α / q'.coeff β = q.coeff α / q.coeff β := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨c, hc, e⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  rw [e, mul_comm, coeff_C_mul, coeff_C_mul, mul_div_mul_left _ _ hc.ne_zero]
theorem w270837 (σ : Ω →ₐ[κ] Ω) (h0 : q ≠ 0) (h : ∀ c ∈ v325187 q, σ c = c) : ∃ c, c ≠ 0 ∧ v182749 σ q = C c * q := by
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 h0
  have n := (_root_.map_ne_zero σ).2 hβ
  refine ⟨σ (q.coeff β) / q.coeff β, div_ne_zero n hβ, MvPolynomial.ext _ _ fun α => ?_⟩
  have := h _ ⟨α, β, rfl⟩
  rw [map_div₀, div_eq_iff n] at this
  rw [coeff_map, coeff_C_mul]
  exact this.trans (by ring)
variable (κ) in
def w673381 (s : Set Ω) (A : w704041 Ω 2) : Prop := ∀ σ : Ω →ₐ[κ] Ω, (∀ a ∈ s, σ a = a) → ∃ c, c ≠ 0 ∧ v182749 σ A = C c * A
theorem w299628 {s : Set Ω} (h0 : q ≠ 0) (h : v325187 q ⊆ s) : w673381 κ s q := fun σ e => w270837 σ h0 fun c hc => e c (h hc)
theorem w037886 (σ : Ω →ₐ[κ] Ω) (y : Fin 3 → Ω) (q : w704041 Ω 2) : eval (σ ∘ y) (v182749 σ q) = σ (eval y q) :=
  (map_eval (σ : Ω →+* Ω) y q).symm

variable [IsAlgClosed κ]
variable (Ω) in
def w910061 {N : ℕ} (f : v838904 κ N) : v838904 Ω N where
  F i := MvPolynomial.map (algebraMap κ Ω) (f.F i)
  d := f.d
  d_pos := f.d_pos
  hom i := (f.hom i).map (algebraMap κ Ω)
  w721993 y h := by_contra fun c => f.w585018 c (funext fun i => by rw [v838904.v987712, aeval_def, ← eval_map, h, Pi.zero_apply])
theorem w376512 (f : v838904 κ 2) (y : Fin 3 → Ω) : (w910061 Ω f).v987712 y = f.v987712 y := funext fun i => aeval_map_algebraMap Ω y (f.F i)
theorem w556773 (f : v838904 κ 2) : (w910061 Ω f).v511422 = MvPolynomial.map (algebraMap κ Ω) f.v511422 := by
  rw [v838904.v511422, v838904.v511422, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => pderiv_map (f := f.F i))
theorem w051246 (f : v838904 κ 2) (y : Fin 3 → Ω) (r : w704041 Ω 2) : eval y (up Ω f r) = eval (f.v987712 y) r :=
  ((w910061 Ω f).w506261 y r).trans (by rw [w376512]; rfl)
theorem w832352 (f g : v838904 κ 2) (r : w704041 Ω 2) : up Ω (f.v115946 g) r = up Ω f (up Ω g r) :=
  (congrArg (bind₁ · r) (funext fun _ => map_bind₁ _ _ _)).trans ((w910061 Ω f).w603443 (w910061 Ω g) r)
omit [IsAlgClosed κ] in
theorem w972818 (f : v838904 κ 2) (r : w704041 Ω 2) : up Ω (f.pow 0) r = r := by simp [up, v838904.pow, v838904.v122109]
theorem w551701.v987712 (h : w551701 κ x) (f : v838904 κ 2) : w551701 κ (f.v987712 x) := fun A a => f.w506261 x A ▸ h _ (f.w047498 a).1
theorem w551701.w410024 (h : w551701 κ (f.v987712 x)) : w551701 κ x := fun A a e => by
  obtain ⟨U, u, V, d⟩ := f.v396411 a
  exact h U u (by rw [← f.w506261, d, map_mul, e, zero_mul])
variable [CharZero κ]
theorem w551701.v511422 (h : w551701 κ x) (f : v838904 κ 2) : eval x (w910061 Ω f).v511422 ≠ 0 := by
  rw [w556773, eval_map]
  exact h _ (w042895.w647353 f.w854214 f.w258796).1
variable [IsAlgClosed Ω]
omit [IsAlgClosed κ] in
theorem w067924 (s : Set Ω) (h : w042895 q) (hA : w042895 A) (c : IsRelPrime q A) (hs : w673381 κ s q) (hs' : w673381 κ s A)
    (e : eval y q = 0) (e' : eval y A = 0) : v343061 y ⊆ v510590 κ s := by
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap κ Ω).injective
  rintro _ ⟨i, j, rfl⟩
  by_cases n : y j = 0
  · exact w365601 (by rw [n, div_zero]; exact zero_mem _)
  refine w571802.2 (w611619 (((w997866 h hA c j).image (· i)).subset ?_))
  rintro _ ⟨σ, rfl⟩
  have k : ∀ G : w704041 Ω 2, w042895 G → w673381 κ s G → eval y G = 0 →
      eval ((σ.restrictScalars κ).toAlgHom ∘ ((y j)⁻¹ • y)) G = 0 := fun G g a e => by
    obtain ⟨c, c0, d⟩ := a (σ.restrictScalars κ).toAlgHom fun c hc => σ.commutes ⟨c, subset_adjoin _ _ hc⟩
    have := w037886 (σ.restrictScalars κ).toAlgHom ((y j)⁻¹ • y) G
    rw [d, map_mul, eval_C, show eval ((y j)⁻¹ • y) G = 0 from (w399216 g.2 _ _).trans (mul_eq_zero_of_right _ e),
      map_zero] at this
    exact (mul_eq_zero.1 this).resolve_left c0
  exact ⟨_, ⟨by simp [n], k q h hs e, k A hA hs' e'⟩,
    by simp [div_eq_inv_mul]⟩

theorem w152851 (d2 : 2 ≤ f.d) (b : ℕ) (h : w551701 κ x) : ∃ G : w704041 Ω 2, G ≠ 0 ∧ ∀ q, v251885 f b q → eval x q = 0 → q ∣ G := by
  classical
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap κ Ω).injective
  obtain ⟨g, hg⟩ : ∃ g, g = f.pow (b * b * b) := ⟨_, rfl⟩
  have fin : {z : Fin 3 → Ω | g.v987712 z = g.v987712 x}.Finite := by
    choose p p1 p2 using fun i => g.w979025 (X i)
    refine (Set.Finite.pi' fun i => ((p i).map (aeval (g.v987712 x)).toRingHom).roots.finite_toSet).subset fun z hz i =>
      (Polynomial.mem_roots ((p1 i).map _).ne_zero).2 ?_
    have := congrArg (aeval z).toRingHom (p2 i)
    rw [Polynomial.hom_eval₂, map_zero] at this
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← hz, ← this]
    congr 1
    · exact RingHom.ext fun A => (g.w506261 z A).symm
    · exact (aeval_X _ _).symm
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin 3 → Ω), ∀ z, z ∈ S ↔ ∃ w, g.v987712 w = g.v987712 x ∧ (w 0)⁻¹ • w = z :=
    ⟨(fin.image _).toFinset, fun z => Set.Finite.mem_toFinset _⟩
  have w605533 : ∀ w, g.v987712 w = g.v987712 x → w551701 κ w := fun w e => .w410024 (f := g) (e ▸ h.v987712 g)
  have key : ∀ q, v251885 f b q → eval x q = 0 → ∀ q', v251885 f b q' → (∀ z ∈ S, eval z q = 0 → eval z q' = 0) → q ∣ q' := by
    intro q m e q' m' sub
    have dg : ∀ q : w704041 Ω 2, v251885 f b q → q.totalDegree ≤ b := fun q m => (m.2.2 0).elim fun r ⟨a, c, d⟩ =>
      (totalDegree_le_of_dvd_of_isDomain (w972818 f r ▸ d) a.1).trans c
    obtain ⟨P', a'⟩ := C.w809121 m.2.1 m.1
    obtain ⟨r, r1, r2, w080042⟩ := m.2.2 (b * b * b)
    obtain ⟨H, h1, h2, h3⟩ := w258876 ((w910061 Ω g).v987712 P'.y) r r1.1 (((w910061 Ω g).w506261 _ _).symm.trans
      ((P'.w316870 ((w910061 Ω g).w295335 r1.2)).2 (a'.dvd.trans (hg ▸ w080042))))
    obtain ⟨P, a⟩ := C.w809121 (r1.v873494 h2) h1
    obtain ⟨o⟩ := C.w167382 (w910061 Ω g) (P' := P') (P := P) (((P'.w316870 ((w910061 Ω g).w295335
      (r1.v873494 h2).2)).1 (((w910061 Ω g).w506261 _ _).trans h3)).trans (_root_.map_dvd _ a.symm.dvd))
    have z0 : ∀ {G G' : w704041 Ω 2} {z}, G ∣ G' → eval z G = 0 → eval z G' = 0 := fun d e =>
      zero_dvd_iff.1 (e ▸ _root_.map_dvd (eval _) d)
    obtain ⟨v, w573381⟩ := P'.w718779 (fun c => h.v164908 0 (congrFun c 0)) (z0 a'.symm.dvd e)
    have le := o.w476043 (v163401 o.φ v) (S.filter fun z => eval z q = 0) fun w hw => by
      obtain ⟨z, hz⟩ := w.w898610 P'.w312418
      obtain ⟨c, hc⟩ := (hw ▸ o.v903378 hz).v633342 (o.v903378 w573381)
      obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c g.d_pos
      rw [w376512, w376512, ← g.v501751] at hc
      have p := w605533 _ hc.symm
      have n := inv_ne_zero (p.v164908 0)
      have ce : w.w615998 P'.y (((t • z) 0)⁻¹ • t • z) := by
        obtain ⟨-, c, hc⟩ := hz
        refine ⟨fun e => (p.smul n).v164908 0 (congrFun e 0), (((t • z) 0)⁻¹ * t) • c, fun i => ?_⟩
        convert (hc i).smul (((t • z) 0)⁻¹ * t) using 1
        simp [Algebra.smul_def, mul_sub, mul_assoc]
      refine ⟨_, Finset.mem_filter.2 ⟨(hS _).2 ⟨_, hc.symm, rfl⟩, (ce.w454966 m.2.1.2).1 ((w877358.w454966 m.2.1.2).2 ?_)⟩, ce,
        (p.smul n).v511422 g⟩
      rw [(P'.w316870 m.2.1.2).2 a'.dvd]
      exact w.w874764 _
    have e1 := o.w965123
    have e2 : P.e ≤ b := (totalDegree_le_of_dvd_of_isDomain (a.dvd.trans h2) r1.1).trans r2
    have w694113 : P'.e ≤ b := (totalDegree_le_of_dvd_of_isDomain a'.dvd m.1.ne_zero).trans (dg q m)
    have w033666 : b * b * b < (w910061 Ω g).d := by rw [hg]; exact (Nat.lt_pow_self d2).trans_eq (f.w302535 _).symm
    have one : ∀ z : S.filter fun z => eval z q = 0, z.1 0 = 1 := fun z => by
      obtain ⟨w, a, c⟩ := (hS _).1 (Finset.mem_filter.1 z.2).1
      exact c ▸ inv_mul_cancel₀ ((w605533 w a).v164908 0)
    refine a'.symm.dvd.trans (P'.w085174 m'.2.1.2 Finset.univ (fun z : S.filter fun z => eval z q = 0 => z.1) ?_
      (fun z c => one_ne_zero ((one z).symm.trans (congrFun c 0))) (fun i j n c e => n (Subtype.ext ?_))
      (fun z _ => z0 a'.symm.dvd (Finset.mem_filter.1 z.2).2) fun z _ => (Finset.mem_filter.1 z.2).elim (sub _))
    · rw [Finset.card_univ, Fintype.card_coe]
      refine (Nat.mul_le_mul (dg q' m') w694113).trans_lt (lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_right (a := b) ?_) le)
      exact w033666.trans_le ((Nat.le_mul_of_pos_right _ P'.w126749).trans (e1.ge.trans (Nat.mul_le_mul_left _ e2)))
    · rw [e, show c = 1 by simpa [one] using (congrFun e 0).symm, one_smul]
  have ch : ∀ Z : Finset (Fin 3 → Ω), ∃ G : w704041 Ω 2, G ≠ 0 ∧ ∀ q, v251885 f b q → eval x q = 0 →
      (S.filter fun z => eval z q = 0) = Z → q ∣ G := fun Z => by
    by_cases e : ∃ q', v251885 f b q' ∧ (S.filter fun z => eval z q' = 0) = Z
    · obtain ⟨q', m', e⟩ := e
      exact ⟨q', m'.1.ne_zero, fun q m a c => key q m a q' m' fun z hz d =>
        (Finset.mem_filter.1 ((c.trans e.symm).subset (Finset.mem_filter.2 ⟨hz, d⟩))).2⟩
    · exact ⟨1, one_ne_zero, fun q m _ c => absurd ⟨q, m, c⟩ e⟩
  choose G g1 g2 using ch
  exact ⟨∏ Z ∈ S.powerset, G Z, Finset.prod_ne_zero_iff.2 fun Z _ => g1 Z, fun q m a => (g2 _ q m a rfl).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_powerset.2 (Finset.filter_subset _ _)))⟩

theorem w315814 : w584338 := fun _ _ _ _ _ _ _ _ _ d b _ h => w152851 d b (.w671779 h)

end
end w901613.W

module
public import P.M36453
import P.M26744
import P.M59446

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']

omit [Fact p.Prime] in
theorem w695311 (z : w300491 p ι S) (v : v973332 dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 := aeval_X _ _

theorem w480998 {z z' : w300491 p ι S}
    (h : ∀ l, WittVector.truncate (dep l) (z l) = WittVector.truncate (dep l) (z' l)) :
    ev K dep z = ev K dep z' := by
  refine algHom_ext fun v => ?_
  rw [w695311, w695311]
  exact w711854.w763967.1 (h v.1.1) v.1.2 v.2

theorem w968919 (φ : S →ₐ[K] S') (z : w300491 p ι S) (Q : v129527 K dep) :
    φ (ev K dep z Q) = ev K dep (w300491.map (φ : S →+* S') z) Q := by
  have : φ.comp (ev K dep z) = ev K dep (w300491.map (φ : S →+* S') z) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, w695311, w695311, w300491.map, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun this Q

theorem w300491.v984210 (f : S →+* S') (x y : w300491 p ι S) : w300491.map f (x + y) = w300491.map f x + w300491.map f y := by
  funext l
  exact _root_.map_add (WittVector.map f) (x l) (y l)

theorem w300491.w117707 (f : S →+* S') (z : ι → ℤ) : w300491.map f (w664217 p S z) = w664217 p S' z := by
  funext l
  exact map_intCast (WittVector.map f) (z l)

theorem w920867 (z : w300491 p ι S) (l : ι) :
    WittVector.truncate (dep l) (w300491.map (ev K dep z : v129527 K dep →+* S) (w317477 p dep K) l) =
      WittVector.truncate (dep l) (z l) := by
  refine w711854.w763967.2 fun j hj => ?_
  rw [w300491.map, WittVector.map_coeff, w711854.w181528 hj]
  exact w695311 z _

theorem w323136 (Q : v129527 K dep) : ev K dep (w317477 p dep K) Q = Q := by
  have : ev K dep (w317477 p dep K) = AlgHom.id K _ := by
    refine algHom_ext fun v => ?_
    rw [w695311, w711854.w995281]
    rfl
  exact DFunLike.congr_fun this Q

theorem w558381 (Q : v129527 K dep) : ev K dep (0 : w300491 p ι K) Q = constantCoeff Q := by
  have : ev K dep (0 : w300491 p ι K) = aeval (0 : v973332 dep → K) := by
    refine algHom_ext fun v => ?_
    rw [w695311, aeval_X]
    exact WittVector.zero_coeff _ _ _
  rw [this, aeval_zero]
  rfl

theorem w049429 [CharP S p] {z z' : ι → ℤ} {l : ι} {n : ℕ} (h : z l ≡ z' l [ZMOD (p : ℤ) ^ n]) :
    WittVector.truncate n (w664217 p S z l) = WittVector.truncate n (w664217 p S z' l) := by
  have hp : WittVector.truncate n ((p : WittVector p S) ^ n) = WittVector.truncate n 0 := by
    refine w711854.w763967.2 fun j hj => ?_
    rw [WittVector.coeff_p_pow_eq_zero p S hj.ne, WittVector.zero_coeff]
  obtain ⟨c, hc⟩ := h.dvd
  have e : w664217 p S z' l = w664217 p S z l + (p : WittVector p S) ^ n * (c : WittVector p S) := by
    rw [w664217, w664217, eq_add_of_sub_eq' hc]
    push_cast
    rfl
  rw [e, map_add, map_mul, hp, map_zero, zero_mul, add_zero]

theorem w657135 (z : ι → ℤ) (l : ι) : (w664217 p S z l).coeff 0 = (z l : S) := by
  exact map_intCast (WittVector.constantCoeff (p := p) (R := S)) (z l)

theorem w258541 (I : v174850 dep) (Q : v129527 K dep) : D p K I Q = (w073250 p dep K Q).coeff I := rfl

private theorem w300491.v708928 {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (g : B →+* E) (f : A →+* B)
    (z : w300491 p ι A) : w300491.map g (w300491.map f z) = w300491.map (g.comp f) z := by
  funext l
  ext j
  simp only [w300491.map, WittVector.map_coeff, RingHom.comp_apply]

private theorem w300491.v558892 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    w300491.map f (0 : w300491 p ι A) = 0 := by
  funext l
  exact _root_.map_zero (WittVector.map f)

private theorem w171339 {A B : Type} [CommRing A] [CommRing B] (f : v129527 A dep →+* v129527 B dep)
    (hf : ∀ v, f (X v) = X v) : w300491.map f (w317477 p dep A) = w317477 p dep B := by
  funext l
  ext1 j
  rw [w300491.map, WittVector.map_coeff]
  by_cases hj : j < dep l
  · rw [w711854.w181528 hj, w711854.w181528 hj, hf]
  · simp [w317477, hj]

omit [Fact p.Prime] in
private theorem w383494 (Q : v129527 K dep) :
    ev K dep (w317477 p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (w317477 p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [w695311, w711854.w995281, mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

variable (K dep) in
private def v908891 (x η : w300491 p ι S) : v129527 (v129527 K dep) dep →ₐ[K] S :=
  aevalTower (ev K dep x) fun v => (η v.1.1).coeff v.1.2

private theorem w096700 (x η : w300491 p ι S) (Q : v129527 K dep) :
    v908891 dep K x η (w073250 p dep K Q) = ev K dep (x + η) Q := by
  rw [w073250, w968919, w300491.v984210, w300491.v708928]
  refine DFunLike.congr_fun (w480998 fun l => ?_) Q
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add, v908891, aevalTower_comp_C, w920867]
  congr 1
  refine w711854.w763967.2 fun j hj => ?_
  rw [w300491.map, WittVector.map_coeff, w711854.w181528 hj]
  exact aevalTower_X _ _ _

omit [Fact p.Prime] in
private theorem w298064 (x η : w300491 p ι S) (I : v174850 dep) (R : v129527 K dep) :
    v908891 dep K x η (monomial I R) = ev K dep x R * ev K dep η (monomial I 1) := by
  rw [monomial_eq, monomial_eq, C_1, one_mul, map_mul, map_finsuppProd, map_finsuppProd, v908891, aevalTower_C]
  simp only [map_pow, aevalTower_X, w695311]

omit [Fact p.Prime] in
private theorem w080302 (x η : w300491 p ι S) {G : v129527 (v129527 K dep) dep} {s : Finset (v174850 dep)} (hs : G.support ⊆ s) :
    v908891 dep K x η G = ∑ I ∈ s, ev K dep x (G.coeff I) * ev K dep η (monomial I 1) := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum, ← Finset.sum_subset hs]
  · exact Finset.sum_congr rfl fun I _ => w298064 x η I _
  · intro I _ hI
    rw [notMem_support_iff.1 hI, map_zero, zero_mul]

theorem v393700 (x η : w300491 p ι S) (Q : v129527 K dep) {s : Finset (v174850 dep)} (hs : (w073250 p dep K Q).support ⊆ s) :
    ev K dep (x + η) Q = ∑ I ∈ s, ev K dep x (D p K I Q) * ev K dep η (monomial I 1) := by
  rw [← w096700, w080302 x η hs]
  rfl

private theorem w772152 (x : w300491 p ι S) (I : v174850 dep) (Q : v129527 K dep) :
    (ev K dep (w300491.map (C : S →+* v129527 S dep) x + w317477 p dep S) Q).coeff I = ev K dep x (D p K I Q) := by
  have h : mapAlgHom (ev K dep x) (w073250 p dep K Q) =
      ev K dep (w300491.map (C : S →+* v129527 S dep) x + w317477 p dep S) Q := by
    rw [w073250, w968919, w300491.v984210, w300491.v708928,
      w171339 (A := v129527 K dep) (B := S) _ fun v => by rw [RingHom.coe_coe, mapAlgHom_apply, map_X]]
    refine DFunLike.congr_fun (w480998 fun l => ?_) Q
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
    congr 1
    refine w711854.w763967.2 fun j hj => ?_
    rw [w300491.map, w300491.map, WittVector.map_coeff, WittVector.map_coeff, w711854.w181528 hj]
    exact (map_C _ _).trans (congrArg C (w695311 x _))
  rw [← h, mapAlgHom_apply, coeff_map]
  rfl

theorem w379477 : D p K (0 : v174850 dep) = 1 := by
  refine LinearMap.ext fun Q => ?_
  have h : (v908891 dep K (w317477 p dep K) 0 : v129527 (v129527 K dep) dep →+* v129527 K dep) = constantCoeff := by
    refine ringHom_ext (fun R => ?_) fun v => ?_
    · rw [RingHom.coe_coe, v908891, aevalTower_C, w323136, constantCoeff_C]
    · rw [RingHom.coe_coe, v908891, aevalTower_X, constantCoeff_X]
      exact WittVector.zero_coeff _ _ _
  have h' := w096700 (w317477 p dep K) 0 Q
  rw [add_zero, w323136, ← RingHom.coe_coe, h] at h'
  exact h'

theorem w797683 (I : v174850 dep) (Q : v129527 K dep) : constantCoeff (D p K I Q) = Q.coeff I := by
  rw [← w558381 (p := p), ← w772152, w300491.v558892, zero_add, w323136]

theorem w079083 [DecidableEq ι] (I : v174850 dep) (Q R : v129527 K dep) :
    D p K I (Q * R) = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, D p K q.1 Q * D p K q.2 R := by
  rw [w258541, map_mul, coeff_mul]
  rfl

theorem w166669 [DecidableEq ι] {I a : v174850 dep} {Q : v129527 K dep} (ha : a ∈ (D p K I Q).support) :
    ∃ b ∈ Q.support, w731930 p b = w731930 p a + w731930 p I := by
  exact w711854.w010129 ha

theorem w440747 [Finite ι] [DecidableEq ι] (w : ι → ℕ) : {a : v174850 dep | w731930 p a = w}.Finite := by
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun v : v973332 dep => w v.1.1)).subset ?_
  rintro a rfl v
  refine Finsupp.le_weight (fun u : v973332 dep => if u.1.1 = v.1.1 then p ^ u.1.2 else 0) ?_ a
  simp [(Fact.out : p.Prime).ne_zero]

private theorem w777844 (I J : v174850 dep) (Q : v129527 K dep) {s : Finset (v174850 dep)} (hs : (w073250 p dep K Q).support ⊆ s) :
    D p K I (D p K J Q) = ∑ L ∈ s, (D p K J (monomial L 1)).coeff I • D p K L Q := by
  have hw : ∀ R : v129527 K dep, ev K dep (w300491.map (C : v129527 (v129527 K dep) dep →+* v129527 (v129527 (v129527 K dep) dep) dep)
      (w300491.map (C : v129527 K dep →+* v129527 (v129527 K dep) dep) (w317477 p dep K))) R = C (C R) := fun R => by
    rw [w300491.v708928]
    have h := w968919 (IsScalarTower.toAlgHom K (v129527 K dep) (v129527 (v129527 (v129527 K dep) dep) dep)) (w317477 p dep K) R
    rw [w323136] at h
    exact h.symm
  rw [w258541 I, w073250, ← w772152, w300491.v984210, add_assoc, v393700 _ _ Q hs, coeff_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [hw, coeff_C_mul, coeff_C_mul, w772152, w383494, coeff_map, algebraMap_eq, mul_comm,
    smul_eq_C_mul]

private theorem w303987 (I J : v174850 dep) (R : v129527 K dep) : (D p K J R).coeff I = (D p K I R).coeff J := by
  classical
  have hw : ∀ T : v129527 K dep, ev K dep (w300491.map (C : v129527 K dep →+* v129527 (v129527 K dep) dep) (w317477 p dep K)) T = C T := fun T => by
    have h := w968919 (IsScalarTower.toAlgHom K (v129527 K dep) (v129527 (v129527 K dep) dep)) (w317477 p dep K) T
    rw [w323136] at h
    exact h.symm
  rw [w258541 J, w073250, add_comm, v393700 _ _ R (s := insert I (w073250 p dep K R).support) (Finset.subset_insert _ _),
    coeff_sum, coeff_sum, Finset.sum_eq_single_of_mem I (Finset.mem_insert_self _ _)]
  · rw [hw, mul_comm, coeff_C_mul, w383494, coeff_map, algebraMap_eq, mul_comm, coeff_C_mul, coeff_monomial]
    simp
  · intro L _ hL
    rw [hw, mul_comm, coeff_C_mul, w383494, coeff_map, algebraMap_eq, mul_comm, coeff_C_mul, coeff_monomial]
    simp [hL]

theorem w934202 [Finite ι] [DecidableEq ι] (I J : v174850 dep) :
    D p K I * D p K J =
      ∑ L ∈ (w440747 (p := p) (w731930 p I + w731930 p J)).toFinset, (D p K J (monomial L 1)).coeff I • D p K L := by
  refine LinearMap.ext fun Q => ?_
  rw [Module.End.mul_apply, LinearMap.sum_apply,
    w777844 I J Q (s := (w440747 (p := p) (w731930 p I + w731930 p J)).toFinset ∪ (w073250 p dep K Q).support)
      Finset.subset_union_right]
  refine (Finset.sum_subset Finset.subset_union_left fun L _ hL => ?_).symm
  have h0 : (D p K J (monomial L 1)).coeff I = 0 := by
    by_contra h
    obtain ⟨b, hb, e⟩ := w166669 (mem_support_iff.2 h)
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)] at e
    exact hL ((Set.Finite.mem_toFinset _).2 e)
  rw [h0, zero_smul]

theorem w424485 (I J : v174850 dep) : Commute (D p K I) (D p K J) := by
  refine LinearMap.ext fun Q => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, w777844 I J Q subset_rfl, w777844 J I Q subset_rfl]
  exact Finset.sum_congr rfl fun L _ => by rw [w303987]

theorem w308340 {A : Type} [CommRing A] (f : K →+* A) (I : v174850 dep) (Q : v129527 K dep) :
    D p A I (MvPolynomial.map f Q) = MvPolynomial.map f (D p K I Q) := by
  let _ : Algebra K A := f.toAlgebra
  have h := w772152 (w317477 p dep A) I Q
  rw [w383494] at h
  refine Eq.trans ?_ h
  rw [w258541, w073250, ev, ev]
  exact congrArg (fun G : v129527 (v129527 A dep) dep => G.coeff I) (aeval_map_algebraMap A _ Q)

theorem w649195 (y : w300491 p ι K) (x : w300491 p ι S) (Q : v129527 K dep) :
    ev K dep x (v159054 dep K y Q) = ev K dep (w300491.map (algebraMap K S) y + x) Q := by
  rw [v159054, w968919, w300491.v984210, w300491.v708928]
  refine DFunLike.congr_fun (w480998 fun l => ?_) Q
  have hC : (ev K dep x : v129527 K dep →+* S).comp C = algebraMap K S := (ev K dep x).comp_algebraMap
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add, w920867, hC]

theorem w540329 : v159054 dep K (0 : w300491 p ι K) = AlgHom.id K _ := by
  refine AlgHom.ext fun Q => ?_
  rw [v159054, w300491.v558892, zero_add, w323136]
  rfl

theorem w150186 (y y' : w300491 p ι K) (Q : v129527 K dep) : v159054 dep K (y + y') Q = v159054 dep K y (v159054 dep K y' Q) := by
  conv_rhs => rw [v159054, w649195]
  rw [v159054, w300491.v984210, add_comm (w300491.map _ y), add_assoc]
  rfl

theorem w111345 {y y' : w300491 p ι K}
    (h : ∀ l, WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    v159054 dep K y = v159054 dep K y' := by
  refine w480998 fun l => ?_
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
  congr 1
  refine w711854.w763967.2 fun j hj => ?_
  rw [w300491.map, w300491.map, WittVector.map_coeff, WittVector.map_coeff, w711854.w763967.1 (h l) j hj]

theorem w047974 (y : w300491 p ι K) (I : v174850 dep) (Q : v129527 K dep) :
    (v159054 dep K y Q).coeff I = ev K dep y (D p K I Q) := by
  exact w772152 y I Q

theorem w461848 (y : w300491 p ι K) (I : v174850 dep) (Q : v129527 K dep) :
    v159054 dep K y (D p K I Q) = D p K I (v159054 dep K y Q) := by
  rw [w258541 I (v159054 dep K y Q), w073250, w649195, v159054, ← w772152, w300491.v984210, w300491.v708928, add_assoc]
  rfl

theorem w663388 [DecidableEq ι] {y : w300491 p ι K} {a : v174850 dep} {Q : v129527 K dep} (ha : a ∈ (v159054 dep K y Q).support) :
    ∃ b ∈ Q.support, (∀ l, w731930 p a l ≤ w731930 p b l) ∧ ∀ l, y l = 0 → w731930 p a l = w731930 p b l := by
  rw [mem_support_iff, w047974, (D p K a Q).as_sum, map_sum] at ha
  obtain ⟨c, hc, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨b, hb, e⟩ := w166669 hc
  refine ⟨b, hb, fun l => by rw [e]; exact Nat.le_add_left _ _, fun l hl => ?_⟩
  have h0 : w731930 p c l = 0 := by
    rw [w731930, Finsupp.weight_apply]
    refine Finset.sum_eq_zero fun v w573381 => ?_
    have w013595 : v.1.1 ≠ l := by
      rintro rfl
      refine w713276 ?_
      rw [ev, aeval_monomial, Finsupp.prod, Finset.prod_eq_zero w573381, mul_zero]
      rw [hl, WittVector.zero_coeff, zero_pow (Finsupp.mem_support_iff.1 w573381)]
    simp [w013595]
  rw [e, Pi.add_apply, h0, zero_add]

theorem w794605 [DecidableEq ι] (v u : v973332 dep) :
    (u = v → D p K (Finsupp.single v 1) (X u) = 1) ∧
    (u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2 → D p K (Finsupp.single v 1) (X u) = 0) ∧
    D p K (Finsupp.single v 1) (X u) ∈ supported K {t : v973332 dep | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2} := by
  rw [w258541, w711854.w582067]
  refine ⟨?_, fun h => ?_, add_mem ?_ (w711854.w161630 u _)⟩
  · rintro rfl
    rw [w711854.w242675 fun h => lt_irrefl _ h.2]
    simp
  · have w713276 : u ≠ v := by
      rintro rfl
      simp at h
    rw [w711854.w242675 fun w573381 => h.elim (fun h => h w573381.1.symm) fun h => lt_asymm h w573381.2]
    simp [w713276]
  · split_ifs
    exacts [one_mem _, zero_mem _]

private theorem w240751 [DecidableEq ι] (v : v973332 dep) (Q R : v129527 K dep) :
    D p K (Finsupp.single v 1) (Q * R) =
      D p K (Finsupp.single v 1) Q * R + Q * D p K (Finsupp.single v 1) R := by
  rw [w079083, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.sum_antidiagonal_succ]
  simp [w379477, add_comm]

theorem w755816 [Finite ι] [DecidableEq ι] (v : v973332 dep) (Q : v129527 K dep) :
    D p K (Finsupp.single v 1) Q = ∑ u : v973332 dep, D p K (Finsupp.single v 1) (X u) * pderiv u Q := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have h0 : (0 : v174850 dep) ≠ Finsupp.single v 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
    rw [w258541, algHom_C]
    change (C (C c) : v129527 (v129527 K dep) dep).coeff _ = _
    simp [coeff_C, h0]
  | add Q R hQ hR => simp only [map_add, hQ, hR, mul_add, Finset.sum_add_distrib]
  | mul_X Q u hQ =>
    rw [w240751, hQ, Finset.sum_mul]
    have h : Q * D p K (Finsupp.single v 1) (X u) =
        ∑ t : v973332 dep, D p K (Finsupp.single v 1) (X t) * (Q * pderiv t (X u)) := by
      rw [Finset.sum_eq_single u]
      · rw [pderiv_X_self, mul_one, mul_comm]
      · intro t _ ht
        rw [pderiv_X_of_ne ht.symm, mul_zero, mul_zero]
      · simp
    rw [h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [pderiv_mul]
    ring

theorem w279293 [Finite ι] [DecidableEq ι] {l : ι} {Q : v129527 K dep}
    (h : ∀ v : v973332 dep, v.1.1 = l → D p K (Finsupp.single v 1) Q = 0) (v : v973332 dep) (w573381 : v.1.1 = l) :
    pderiv v Q = 0 := by
  induction hn : dep l - v.1.2 using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    have e := w755816 (p := p) v Q
    rw [h v w573381, Finset.sum_eq_single v, (w794605 v v).1 rfl, one_mul] at e
    · exact e.symm
    · intro u _ hu
      by_cases hlt : u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2
      · rw [(w794605 v u).2.1 hlt, zero_mul]
      · push Not at hlt
        have hul : u.1.1 = l := hlt.1.trans w573381
        have w378092 : v.1.2 < u.1.2 := lt_of_le_of_ne hlt.2 fun e' => hu (w711854.w376960 hlt.1 e'.symm)
        have hu2 : u.1.2 < dep l := hul ▸ u.2
        rw [ih (dep l - u.1.2) (by omega) u hul rfl, mul_zero]
    · simp

end w357961.w560388.w846893

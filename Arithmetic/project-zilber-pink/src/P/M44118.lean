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
theorem w695311 (z : w300491 p ι S) (v : v973332 dep) : ev K dep z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _
theorem w480998 {z z' : w300491 p ι S}
    (h : ∀ l, WittVector.truncate (dep l) (z l) = WittVector.truncate (dep l) (z' l)) :
    ev K dep z = ev K dep z' :=
  algHom_ext fun v => by rw [w695311, w695311]; exact w711854.w763967.1 (h _) _ v.2
theorem w968919 (φ : S →ₐ[K] S') (z : w300491 p ι S) (Q : v129527 K dep) :
    φ (ev K dep z Q) = ev K dep (w300491.map (φ : S →+* S') z) Q := by
  rw [← AlgHom.comp_apply]; congr 1; ext v; simp [w695311, w300491.map]
theorem w300491.v984210 (f : S →+* S') (x y : w300491 p ι S) :
    w300491.map f (x + y) = w300491.map f x + w300491.map f y :=
  _root_.funext fun _ => _root_.map_add (WittVector.map f) _ _
theorem w300491.w117707 (f : S →+* S') (z : ι → ℤ) : w300491.map f (w664217 p S z) = w664217 p S' z :=
  _root_.funext fun _ => _root_.map_intCast (WittVector.map f) _
theorem w920867 (z : w300491 p ι S) (l : ι) :
    WittVector.truncate (dep l) (w300491.map (ev K dep z : v129527 K dep →+* S) (w317477 p dep K) l) =
      WittVector.truncate (dep l) (z l) :=
  w711854.w763967.2 fun j h => by
    simp [w300491.map, w711854.w181528 h, w711854.v538665]; exact w695311 _ _
theorem w323136 (Q : v129527 K dep) : ev K dep (w317477 p dep K) Q = Q := by
  simp [ev, w711854.w995281]
theorem w558381 (Q : v129527 K dep) : ev K dep (0 : w300491 p ι K) Q = constantCoeff Q := by
  simp [ev]
theorem w049429 [CharP S p] {z z' : ι → ℤ} {l : ι} {n : ℕ}
    (h : z l ≡ z' l [ZMOD (p : ℤ) ^ n]) :
    WittVector.truncate n (w664217 p S z l) = WittVector.truncate n (w664217 p S z' l) := by
  have := TruncatedWittVector.charP_zmod p n
  have e : WittVector.truncate n (z l : WittVector p (ZMod p)) =
      WittVector.truncate n (z' l : WittVector p (ZMod p)) := by
    rw [_root_.map_intCast, _root_.map_intCast, CharP.intCast_eq_intCast _ (p ^ n)]
    exact_mod_cast h
  simp only [w664217, ← _root_.map_intCast (WittVector.map (p := p) (ZMod.castHom dvd_rfl S)) (z l),
    ← _root_.map_intCast (WittVector.map (p := p) (ZMod.castHom dvd_rfl S)) (z' l)]
  exact w711854.w763967.2 fun j hj => by
    simp only [WittVector.map_coeff, w711854.w763967.1 e j hj]
theorem w657135 (z : ι → ℤ) (l : ι) : (w664217 p S z l).coeff 0 = (z l : S) :=
  _root_.map_intCast (WittVector.constantCoeff (p := p)) (z l)
theorem w258541 (I : v174850 dep) (Q : v129527 K dep) : D p K I Q = (w073250 p dep K Q).coeff I := rfl
private theorem w300491.v708928 {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (g : B →+* E)
    (f : A →+* B) (z : w300491 p ι A) : w300491.map g (w300491.map f z) = w300491.map (g.comp f) z := rfl
private theorem w300491.v558892 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    w300491.map f (0 : w300491 p ι A) = 0 :=
  _root_.funext fun _ => _root_.map_zero (WittVector.map f)
private theorem w171339 {A B : Type} [CommRing A] [CommRing B] (f : v129527 A dep →+* v129527 B dep)
    (hf : ∀ v, f (X v) = X v) : w300491.map f (w317477 p dep A) = w317477 p dep B := by
  refine _root_.funext fun l => WittVector.ext fun j => ?_
  simp only [w300491.map, w317477, WittVector.map_coeff, WittVector.coeff_mk]
  split_ifs
  exacts [hf _, _root_.map_zero f]
omit [Fact p.Prime] in
private theorem w383494 (Q : v129527 K dep) :
    ev K dep (w317477 p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  induction Q using MvPolynomial.induction_on <;>
    simp_all [w695311, w711854.w995281, MvPolynomial.algebraMap_apply]
private theorem w850502 (y : w300491 p ι S) (R : v129527 K dep) :
    ev K dep (w300491.map (C : S →+* v129527 S dep) y) R = C (ev K dep y R) := by
  induction R using MvPolynomial.induction_on <;>
    simp_all [w695311, w300491.map, MvPolynomial.algebraMap_apply]
omit [Fact p.Prime] in
private theorem w632716 (φ : v129527 K dep →ₐ[K] S) : (φ : v129527 K dep →+* S).comp C = algebraMap K S :=
  RingHom.ext (algHom_C φ)
variable (K dep) in
private def v908891 (x η : w300491 p ι S) : v129527 (v129527 K dep) dep →ₐ[K] S :=
  aevalTower (ev K dep x) fun v => (η v.1.1).coeff v.1.2

private theorem w096700 (x η : w300491 p ι S) (Q : v129527 K dep) :
    v908891 dep K x η (w073250 p dep K Q) = ev K dep (x + η) Q := by
  rw [w073250, w968919, w300491.v984210, w300491.v708928, show ((v908891 dep K x η : v129527 (v129527 K dep) dep →+* S).comp C)
    = (ev K dep x : v129527 K dep →+* S) from RingHom.ext fun q => by simp [v908891]]
  refine congr($(w480998 fun l => ?_) Q)
  rw [Pi.add_apply, Pi.add_apply, _root_.map_add, _root_.map_add, w920867]
  exact congrArg _ (w711854.w763967.2 fun j h => by
    simp only [w300491.map, WittVector.map_coeff, w711854.w181528 h]
    exact aevalTower_X _ _ _)
omit [Fact p.Prime] in
private theorem w298064 (x η : w300491 p ι S) (I : v174850 dep) (R : v129527 K dep) :
    v908891 dep K x η (monomial I R) = ev K dep x R * ev K dep η (monomial I 1) := by
  rw [show monomial I R = C R * monomial I 1 by rw [C_mul_monomial, mul_one], _root_.map_mul]
  congr 1
  · exact aevalTower_C _ _ _
  · show eval₂ _ _ _ = aeval _ _
    rw [eval₂_monomial, aeval_monomial, _root_.map_one, _root_.map_one]
omit [Fact p.Prime] in
private theorem w080302 (x η : w300491 p ι S) {G : v129527 (v129527 K dep) dep} {s : Finset (v174850 dep)}
    (hs : G.support ⊆ s) :
    v908891 dep K x η G = ∑ I ∈ s, ev K dep x (G.coeff I) * ev K dep η (monomial I 1) := by
  conv_lhs => rw [G.as_sum]
  simp only [_root_.map_sum, w298064]
  exact Finset.sum_subset hs fun I _ h => by simp only [mem_support_iff, not_not] at h; simp [h]
theorem v393700 (x η : w300491 p ι S) (Q : v129527 K dep) {s : Finset (v174850 dep)}
    (hs : (w073250 p dep K Q).support ⊆ s) :
    ev K dep (x + η) Q = ∑ I ∈ s, ev K dep x (D p K I Q) * ev K dep η (monomial I 1) := by
  rw [← w096700, w080302 _ _ hs]; rfl
private theorem w772152 (x : w300491 p ι S) (I : v174850 dep) (Q : v129527 K dep) :
    (ev K dep (w300491.map (C : S →+* v129527 S dep) x + w317477 p dep S) Q).coeff I =
      ev K dep x (D p K I Q) := by
  classical
  rw [v393700 _ _ Q (Finset.subset_insert I _)]
  simp [w850502, w383494, coeff_sum, coeff_monomial]
theorem w379477 : D p K (0 : v174850 dep) = 1 := by
  classical
  refine LinearMap.ext fun Q => ?_
  have := v393700 (w317477 p dep K) 0 Q (Finset.subset_insert 0 (w073250 p dep K Q).support)
  simp only [add_zero, w323136] at this
  simp only [ev, Pi.zero_apply, WittVector.zero_coeff, aeval_zero',
    constantCoeff_monomial] at this
  simpa using this.symm
theorem w797683 (I : v174850 dep) (Q : v129527 K dep) :
    constantCoeff (D p K I Q) = Q.coeff I := by
  rw [← w558381 (p := p), ← w772152, w300491.v558892, zero_add, w323136]
theorem w079083 [DecidableEq ι] (I : v174850 dep) (Q R : v129527 K dep) :
    D p K I (Q * R) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, D p K q.1 Q * D p K q.2 R := by
  simp only [w258541, _root_.map_mul, coeff_mul]
theorem w166669 [DecidableEq ι] {I a : v174850 dep} {Q : v129527 K dep} (ha : a ∈ (D p K I Q).support) :
    ∃ b ∈ Q.support, w731930 p b = w731930 p a + w731930 p I :=
  w711854.w010129 ha
theorem w440747 [Finite ι] [DecidableEq ι] (w : ι → ℕ) :
    {a : v174850 dep | w731930 p a = w}.Finite :=
  (Set.finite_Icc 0 (Finsupp.equivFunOnFinite.symm fun v : v973332 dep => w v.1.1)).subset
    fun a ha => ⟨zero_le, fun v => by
      show a v ≤ w v.1.1
      rw [← show w731930 p a = w from ha]
      exact Finsupp.le_weight _ (by simp [(Fact.out : p.Prime).ne_zero]) a⟩
private theorem w777844 (I J : v174850 dep) (Q : v129527 K dep) {s : Finset (v174850 dep)}
    (hs : (w073250 p dep K Q).support ⊆ s) :
    D p K I (D p K J Q) = ∑ L ∈ s, (D p K J (monomial L 1)).coeff I • D p K L Q := by
  rw [← w323136 (p := p) (D p K I (D p K J Q)), ← w772152, ← w772152, w300491.v984210,
    add_assoc, v393700 _ _ Q hs]
  simp [coeff_sum, w850502, w323136, w772152, w383494, coeff_map, smul_eq_C_mul,
    mul_comm]
private theorem w303987 (I J : v174850 dep) (R : v129527 K dep) :
    (D p K J R).coeff I = (D p K I R).coeff J := by
  classical
  conv_lhs => rw [w258541, w073250, add_comm, v393700 _ _ R (Finset.subset_insert I _)]
  simp [w850502, w323136, w383494, coeff_sum, coeff_map, coeff_monomial, mul_comm _ (C _)]
theorem w934202 [Finite ι] [DecidableEq ι] (I J : v174850 dep) :
    D p K I * D p K J =
      ∑ L ∈ (w440747 (p := p) (w731930 p I + w731930 p J)).toFinset,
        (D p K J (monomial L 1)).coeff I • D p K L := by
  refine LinearMap.ext fun Q => ?_
  simp only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    w777844 I J Q (Finset.subset_union_right
      (s₁ := (w440747 (p := p) (dep := dep) (w731930 p I + w731930 p J)).toFinset))]
  refine (Finset.sum_subset Finset.subset_union_left fun L _ hL => ?_).symm
  by_cases h : (D p K J (monomial L 1)).coeff I = 0
  · simp [h]
  obtain ⟨b, hb, e⟩ := w166669 (mem_support_iff.2 h)
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset hb)
  exact (hL (by simpa using e)).elim
theorem w424485 (I J : v174850 dep) : Commute (D p K I) (D p K J) :=
  LinearMap.ext fun Q => by simp only [Module.End.mul_apply, w777844 _ _ Q subset_rfl, w303987 I J]
theorem w308340 {A : Type} [CommRing A] (f : K →+* A) (I : v174850 dep) (Q : v129527 K dep) :
    D p A I (MvPolynomial.map f Q) = MvPolynomial.map f (D p K I Q) := by
  have w167635 : w300491.map (MvPolynomial.map (MvPolynomial.map f))
      (w300491.map C (w317477 p dep K) + w317477 p dep (v129527 K dep)) =
        w300491.map C (w317477 p dep A) + w317477 p dep (v129527 A dep) := by
    rw [w300491.v984210, w300491.v708928, map_comp_C, ← w300491.v708928, w171339 _ fun _ => map_X _ _,
      w171339 _ fun _ => map_X _ _]
  rw [w258541, w258541, ← coeff_map]
  refine congrArg (fun P : v129527 (v129527 A dep) dep => P.coeff I) ?_
  induction Q using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add Q R hQ hR => simp [hQ, hR]
  | mul_X Q v ih =>
    rw [_root_.map_mul, _root_.map_mul, map_X, _root_.map_mul, ih, w073250, w073250, w695311, w695311, ← w167635,
      _root_.map_mul]; rfl
theorem w649195 (y : w300491 p ι K) (x : w300491 p ι S) (Q : v129527 K dep) :
    ev K dep x (v159054 dep K y Q) = ev K dep (w300491.map (algebraMap K S) y + x) Q := by
  rw [v159054, w968919, w300491.v984210, w300491.v708928, w632716]
  refine congr($(w480998 fun l => ?_) Q)
  rw [Pi.add_apply, Pi.add_apply, _root_.map_add, _root_.map_add, w920867]
theorem w540329 : v159054 dep K (0 : w300491 p ι K) = AlgHom.id K _ :=
  AlgHom.ext fun Q => by simp [v159054, w300491.v558892, w323136]
theorem w150186 (y y' : w300491 p ι K) (Q : v129527 K dep) :
    v159054 dep K (y + y') Q = v159054 dep K y (v159054 dep K y' Q) := by
  simp only [v159054]
  rw [w968919, w300491.v984210, w300491.v984210, w300491.v708928, w632716, algebraMap_eq]
  refine congr($(w480998 fun l => ?_) Q)
  simp only [Pi.add_apply, _root_.map_add, w920867]; abel
theorem w111345 {y y' : w300491 p ι K}
    (h : ∀ l, WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    v159054 dep K y = v159054 dep K y' :=
  w480998 fun l => by
    simp only [Pi.add_apply, _root_.map_add]
    congr 1
    exact w711854.w763967.2 fun j hj => by
      simp only [w300491.map, WittVector.map_coeff, w711854.w763967.1 (h l) j hj]
theorem w047974 (y : w300491 p ι K) (I : v174850 dep) (Q : v129527 K dep) :
    (v159054 dep K y Q).coeff I = ev K dep y (D p K I Q) :=
  w772152 y I Q
theorem w461848 (y : w300491 p ι K) (I : v174850 dep) (Q : v129527 K dep) :
    v159054 dep K y (D p K I Q) = D p K I (v159054 dep K y Q) := by
  rw [← w323136 (p := p) (v159054 dep K y (D p K I Q)), ← w323136 (p := p) (D p K I (v159054 dep K y Q)), w649195,
    ← w772152, ← w772152, w649195]
  simp only [w300491.v984210, w300491.v708928, IsScalarTower.algebraMap_eq K (v129527 K dep) (v129527 (v129527 K dep) dep),
    algebraMap_eq, add_assoc]
theorem w663388 [DecidableEq ι] {y : w300491 p ι K} {a : v174850 dep} {Q : v129527 K dep}
    (ha : a ∈ (v159054 dep K y Q).support) :
    ∃ b ∈ Q.support, (∀ l, w731930 p a l ≤ w731930 p b l) ∧ ∀ l, y l = 0 → w731930 p a l = w731930 p b l := by
  rw [mem_support_iff, w047974, ev, aeval_def, eval₂_eq] at ha
  obtain ⟨c, hc, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨b, hb, e⟩ := w166669 hc
  refine ⟨b, hb, fun l => by simp [e], fun l hl => ?_⟩
  suffices w731930 p c l = 0 by simp [e, this]
  simp only [w731930, Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun v w573381 => ?_
  split_ifs with h
  · exact (w713276 (by rw [Finset.prod_eq_zero w573381 (by simp [h, hl, Finsupp.mem_support_iff.1 w573381]),
      mul_zero])).elim
  · simp
theorem w794605 [DecidableEq ι] (v u : v973332 dep) :
    (u = v → D p K (Finsupp.single v 1) (X u) = 1) ∧
    (u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2 → D p K (Finsupp.single v 1) (X u) = 0) ∧
    D p K (Finsupp.single v 1) (X u) ∈
      supported K {t : v973332 dep | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2} := by
  rw [w258541, w711854.w582067]
  refine ⟨fun h => ?_, fun h => ?_, add_mem ?_ (w711854.w161630 u _)⟩
  · subst h; rw [if_pos rfl, w711854.w242675 (by simp [w711854.v746011]), add_zero]
  · rw [if_neg (by rintro rfl; simp at h), zero_add,
      w711854.w242675 (by
        rintro ⟨h1, h2⟩; rcases h with h | h; exacts [h h1.symm, by omega])]
  · split_ifs
    exacts [one_mem _, zero_mem _]
private theorem w240751 [DecidableEq ι] (v : v973332 dep) (Q R : v129527 K dep) :
    D p K (Finsupp.single v 1) (Q * R) =
      D p K (Finsupp.single v 1) Q * R + Q * D p K (Finsupp.single v 1) R := by
  rw [w079083, Finsupp.antidiagonal_single, Finset.sum_map,
    show Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} from rfl]
  simp [w379477, add_comm]
theorem w755816 [Finite ι] [DecidableEq ι] (v : v973332 dep) (Q : v129527 K dep) :
    D p K (Finsupp.single v 1) Q =
      ∑ u : v973332 dep, D p K (Finsupp.single v 1) (X u) * pderiv u Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [w258541, MvPolynomial.algebraMap_apply, coeff_C, eq_comm (a := (0 : v174850 dep))]
  | add Q R hQ hR => simp [hQ, hR, mul_add, Finset.sum_add_distrib]
  | mul_X Q w h =>
    rw [w240751, h]
    simp [Derivation.leibniz, pderiv_X, Pi.single_apply, mul_add, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum, mul_comm, mul_left_comm, add_comm]
theorem w279293 [Finite ι] [DecidableEq ι] {l : ι} {Q : v129527 K dep}
    (h : ∀ v : v973332 dep, v.1.1 = l → D p K (Finsupp.single v 1) Q = 0) (v : v973332 dep)
    (w573381 : v.1.1 = l) : pderiv v Q = 0 := by
  suffices ∀ k, ∀ v : v973332 dep, v.1.1 = l → dep l - v.1.2 = k → pderiv v Q = 0 from
    this _ v w573381 rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v w573381 hk
    have key : ∑ u : v973332 dep, D p K (Finsupp.single v 1) (X u) * pderiv u Q =
        D p K (Finsupp.single v 1) (X v) * pderiv v Q := by
      refine Finset.sum_eq_single v (fun u _ huv => ?_) (by simp)
      by_cases hb : u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2
      · rw [(w794605 v u).2.1 hb, zero_mul]
      push_neg at hb
      have w713276 : v.1.2 ≠ u.1.2 := fun e => huv (w711854.w376960 hb.1 e.symm)
      have hu := u.2
      rw [hb.1, w573381] at hu
      rw [ih _ (by omega) u (hb.1.trans w573381) rfl, mul_zero]
    have := h v w573381
    rwa [w755816, key, (w794605 v v).1 rfl, one_mul] at this
end w357961.w560388.w846893

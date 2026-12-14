module
public import P.M84201
public import P.M21337
public import P.M38419

@[expose] public section

noncomputable section
namespace w387988.w430892.w366495
open MvPolynomial w473788
variable (S : w192698)

section
variable {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem w184456 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.v294081 M}
    {x y : Fin (S.r + 1) → M} (hx : P.v753664 x) (hy : P.v753664 y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.w317189 hy
  rw [w883088.w465852 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

private theorem w750300 {A : Type} [CommRing A] [Algebra S.E A] (i : A →ₐ[S.E] K)
    (hi : Function.Injective i) (φ : A →ₐ[S.E] L) {J : AddSubgroup (S.G.v294081 K × S.G.v294081 L)}
    (w513829 : ∀ P p, (P, p) ∈ J ↔ ∃ z : Fin (S.r + 1) → A, P.v753664 (fun l => i (z l)) ∧ p.v753664 fun l => φ (z l))
    {P : S.G.v294081 K} {p : S.G.v294081 L} (h : (P, p) ∈ J) {x : Fin (S.r + 1) → A} {o : Fin (S.r + 1)} (hxo : x o = 1)
    (hP : P.v753664 fun l => i (x l)) : p.v753664 fun l => φ (x l) := by
  obtain ⟨z, hPz, hpz⟩ := (w513829 P p).1 h
  obtain ⟨u, -, hz⟩ := hP.w317189 hPz
  have w884877 : ∀ l, z l = z o * x l := by
    intro l
    apply hi
    have h1 := congrFun hz l
    have h2 := congrFun hz o
    simp only [Pi.smul_apply, smul_eq_mul, hxo, map_one, mul_one] at h1 h2
    rw [map_mul, h1, h2]
  have w009116 : p.v753664 (φ (z o) • fun l => φ (x l)) := by
    convert hpz using 1
    funext l
    rw [w884877 l, map_mul]
    rfl
  have hc : φ (z o) ≠ 0 := by
    intro h0
    obtain ⟨w713276, -⟩ := w009116
    exact w713276 (by rw [h0, zero_smul])
  have := w009116.smul (inv_ne_zero hc)
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

private theorem w208111 {A : Type} [CommRing A] [Algebra S.E A] (i : A →ₐ[S.E] K)
    (hi : Function.Injective i) (φ : A →ₐ[S.E] L) {x : Fin (S.r + 1) → A} {o : Fin (S.r + 1)}
    (ho : S.ω.w402805 o fun l => i (x l)) : ∃ p : S.G.v294081 L, p.v753664 fun l => φ (x l) := by
  refine v294081.w345183 S.homogeneous (fun j => ?_) ⟨o, ho.1, ?_⟩
  · have h1 : aeval (fun l => i (x l)) (map (algebraMap S.k S.E) (S.ρ j)) = 0 := by
      rw [aeval_map_algebraMap]
      exact ho.2.2 j
    rw [w883088.w075495] at h1
    have h2 : aeval x (map (algebraMap S.k S.E) (S.ρ j)) = 0 := hi (h1.trans (map_zero i).symm)
    have h3 := w883088.w075495 φ x (map (algebraMap S.k S.E) (S.ρ j))
    rwa [h2, map_zero, aeval_map_algebraMap] at h3
  · have hxo : x o = 1 := hi (by rw [map_one]; exact ho.2.1)
    show φ (x o) ≠ 0
    rw [hxo, map_one]
    exact one_ne_zero

private theorem v835390 {s : Set K} (hs : s.Finite) : (Algebra.adjoin S.E s).FG :=
  ⟨hs.toFinset, by rw [Set.Finite.coe_toFinset]⟩

private theorem w492346 (T : Subalgebra S.E K) (hT : T.FG) : Nonempty (T →ₐ[S.E] S.E) := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  haveI : Algebra.FiniteType S.E T := (Subalgebra.fg_iff_finiteType T).1 hT
  obtain ⟨f, w029106, w855606⟩ := w736953 S.E T (algebraMap S.E T).injective
  obtain ⟨ψ, hψ, -⟩ := w855606 S.E (RingHom.id S.E) w029106
  exact ⟨{ ψ with commutes' := fun e => RingHom.congr_fun hψ e }⟩

private theorem w981183 {Z : S.G.v294081 K} {H₀ : AddSubgroup (S.G.v294081 S.E)} (w512847 : S.w213036 Z = H₀)
    (m : ℕ) : Z.w440010 S.E (m • Z) := by
  have h1 : S.w785189 (S.w213036 Z) Z := (w192698.w382609.w223748 S Z Z).2 fun _ _ _ h => h
  have h2 := w052364.w936015 S h1 (m : ℤ)
  rw [natCast_zsmul] at h2
  refine (w192698.w382609.w223748 S Z (m • Z)).1 fun q e hq w307406 => h2 q e hq ?_
  rintro _ ⟨p, hp, rfl⟩
  apply w307406
  rw [w512847] at hp ⊢
  exact H₀.zsmul_mem hp m

private theorem w382057 {Z : S.G.v294081 K} (w512847 : S.v129616 Z) {m : ℕ} (hm : m ≠ 0)
    (h : Z.w440010 S.E (m • Z)) : (m • Z).w440010 S.E Z := by
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  obtain ⟨o, x, ho, hx⟩ := v294081.w940428 S.homogeneous (m • Z)
  obtain ⟨b, y, -, hy⟩ := v294081.w940428 S.homogeneous Z
  have hyo : y o ≠ 0 := h.v915263 hy hx (by rw [ho.2.1]; exact one_ne_zero)
  have hξ : Z.v753664 ((y o)⁻¹ • y) := hy.smul (inv_ne_zero hyo)
  have w938824 : ((y o)⁻¹ • y) o = 1 := by simp [hyo]
  have w554500 : S.ω.w402805 o ((y o)⁻¹ • y) := ⟨ho.1, w938824, fun i => hξ.v754373 S.homogeneous i⟩
  have htop := w192698.w382609.v129616.w477668 S w512847 hξ
  set K' := IntermediateField.adjoin S.E (Set.range x)
  haveI : CharZero K' := charZero_of_injective_algebraMap (algebraMap S.E K').injective
  have hD : ∀ (D : Derivation K' K K) t, D t = 0 := by
    intro D t
    set D₁ : Derivation S.E K K := D.restrictScalars S.E
    have w863052 : ∀ a, S.G.v489398 S.homogeneous a (D₁.restrictScalars S.k) Z = 0 := by
      intro a
      have h1 : S.G.v489398 S.homogeneous a (D₁.restrictScalars S.k) (m • Z) = 0 := by
        rw [w473788.w606158.w326862 S.G S.homogeneous a _ hx ho]
        refine Finset.sum_eq_zero fun l _ => ?_
        have hxl : D (x l) = 0 :=
          D.map_algebraMap (⟨x l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩ : K')
        simp [D₁, hxl]
      rw [map_nsmul, nsmul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 hm)
    have w217862 := S.spanning K o _ w554500 (D₁.restrictScalars S.k) fun a => by
      rw [← w473788.w606158.w326862 S.G S.homogeneous a _ hξ w554500]
      exact w863052 a
    have ht : t ∈ IntermediateField.adjoin S.E (Set.range ((y o)⁻¹ • y)) := htop ▸ IntermediateField.mem_top
    exact w671996.w715105 D₁ (S := Set.range ((y o)⁻¹ • y))
      (by rintro _ ⟨l, rfl⟩; exact w217862 l)
      (isAlgebraic_algebraMap (⟨t, ht⟩ : IntermediateField.adjoin S.E (Set.range ((y o)⁻¹ • y))))
  haveI : Algebra.IsAlgebraic K' K :=
    ⟨fun t => w671996.w832477 (E := K') fun D => hD D t⟩
  have w592256 : Algebra.trdeg S.E K = Algebra.trdeg S.E K' := by
    rw [← trdeg_add_eq (R := S.E) (S := K') (A := K), trdeg_eq_zero (R := K') (A := K), add_zero]
  refine h.w025440 hξ hx w938824 ho.2.1 (le_of_eq ?_)
  rw [htop, IntermediateField.topEquiv.trdeg_eq, w592256]

private theorem w261796 {Z : S.G.v294081 K} {m : ℕ} (h : (m • Z).w440010 S.E Z) :
    ∃ (G : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), G.IsHomogeneous e ∧ aeval (m • Z).1.rep G ≠ 0 ∧
      ∀ p ∈ S.w213036 (m • Z), aeval p.1.rep G ≠ 0 → ∃ a ∈ S.w213036 Z, m • a = p := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨o, y, ho, hy⟩ := v294081.w940428 S.homogeneous Z
  have hwo : (m • Z).1.rep o ≠ 0 := h.v915263 (v294081.w627354 _) hy (by rw [ho.2.1]; exact one_ne_zero)
  set y' : Fin (S.r + 1) → K := ((m • Z).1.rep o)⁻¹ • (m • Z).1.rep
  have hy' : (m • Z).v753664 y' := (v294081.w627354 _).smul (inv_ne_zero hwo)
  have w669814 : y' o = 1 := by simp [y', hwo]
  set R := (aeval y' : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  set T := Algebra.adjoin S.E (Set.range y ∪ Set.range y')
  have hRT : R ≤ T := by
    have hR : R = Algebra.adjoin S.E (Set.range y') := (Algebra.adjoin_range_eq_range_aeval S.E y').symm
    rw [hR]
    exact Algebra.adjoin_mono Set.subset_union_right
  letI : Algebra R T := (Subalgebra.inclusion hRT).toRingHom.toAlgebra
  haveI : IsScalarTower S.E R T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType S.E T := (Subalgebra.fg_iff_finiteType T).1
    (v835390 S ((Set.finite_range y).union (Set.finite_range y')))
  haveI : Algebra.FiniteType R T := Algebra.FiniteType.of_restrictScalars_finiteType S.E R T
  obtain ⟨f, w029106, w855606⟩ := w736953 R T (Subalgebra.inclusion_injective hRT)
  obtain ⟨F, hF⟩ := (AlgHom.mem_range _).1 f.2
  obtain ⟨w620216, w023467, w000881⟩ := w810767 F o F.totalDegree le_rfl
  have hG := (isHomogeneous_X S.E o).mul w023467
  refine ⟨X o * w620216, 1 + F.totalDegree, hG, ?_, ?_⟩
  · have hf : (f : K) ≠ 0 := fun h0 => w029106 (Subtype.ext h0)
    rw [Ne, w184456 S (v294081.w627354 _) hy' hG, map_mul, aeval_X, w669814, one_mul, w000881 K y' w669814, hF]
    exact hf
  intro p hp w268925
  have hpo : p.1.rep o ≠ 0 := fun h0 => w268925 (by simp [h0])
  set x := (p.1.rep o)⁻¹ • p.1.rep
  have hx : p.v753664 x := (v294081.w627354 p).smul (inv_ne_zero hpo)
  have hxo : x o = 1 := by simp [x, hpo]
  obtain ⟨φ, hφ⟩ := w883088.w116598 (E := S.E) y' x
    ((v294081.w486827 hy' hx w669814 hxo).1 hp)
  have w195420 : φ.comp (aeval y').rangeRestrict = aeval x := MvPolynomial.algHom_ext fun l => by
    rw [AlgHom.comp_apply, aeval_X, ← hφ l]
    congr 1
    exact Subtype.ext (aeval_X y' l)
  have w285404 : φ f ≠ 0 := by
    have hfq : f = (aeval y').rangeRestrict F := Subtype.ext hF.symm
    rw [hfq, ← AlgHom.comp_apply, w195420, ← w000881 S.E x hxo]
    intro h0
    apply w268925
    rw [w184456 S (v294081.w627354 p) hx hG, map_mul, h0, mul_zero]
  obtain ⟨ψ, hψ, -⟩ := w855606 S.E φ.toRingHom w285404
  have w525823 : ∀ r : R, ψ (algebraMap R T r) = φ r := fun r => RingHom.congr_fun hψ r
  have hcomm : ∀ e : S.E, ψ (algebraMap S.E T e) = e := fun e => by
    have := w525823 (algebraMap S.E R e)
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes] at this
    exact this
  let χ : T →ₐ[S.E] S.E := { ψ with commutes' := hcomm }
  let w915658 : Fin (S.r + 1) → T := fun l => ⟨y l, Algebra.subset_adjoin (Or.inl ⟨l, rfl⟩)⟩
  let w750508 : Fin (S.r + 1) → R := fun l => ⟨y' l, X l, aeval_X y' l⟩
  obtain ⟨J, w513829, -⟩ := w192698.w382609.w255103 S T.val Subtype.val_injective χ
  obtain ⟨v', hv'⟩ := w208111 S T.val Subtype.val_injective χ (x := w915658) ho
  have w781847 : (Z, v') ∈ J := (w513829 Z v').2 ⟨w915658, hy, hv'⟩
  have w430291 : (m • Z, m • v') ∈ J := J.nsmul_mem w781847 m
  have w495259 := w750300 S T.val Subtype.val_injective χ w513829 w430291 (x := fun l => algebraMap R T (w750508 l))
    (o := o) (Subtype.ext w669814) hy'
  have w721131 : (fun l => χ (algebraMap R T (w750508 l))) = x := funext fun l => (w525823 _).trans (hφ l)
  rw [w721131] at w495259
  exact ⟨v', v294081.w068481 T.val Subtype.val_injective χ w915658 hy hv', v294081.v753664.ext w495259 hx⟩

private theorem w159217 {W : S.G.v294081 K} {H₀ : AddSubgroup (S.G.v294081 S.E)} (hW : S.w213036 W = H₀)
    {G : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hG : G.IsHomogeneous e) (w325820 : aeval W.1.rep G ≠ 0)
    {v : S.G.v294081 S.E} (w573381 : v ∈ H₀) : ∃ u ∈ H₀, aeval u.1.rep G ≠ 0 ∧ aeval (u + v).1.rep G ≠ 0 := by
  classical
  have w428092 : ∀ t : S.G.v294081 S.E, S.const S.E t = t := fun t => S.G.v999108 S.homogeneous t
  have hsub : S.w213036 W ⊆ S.w213036 (W + S.const K v) := by
    intro p hp
    have w710571 : p - v ∈ S.w213036 W := by
      rw [hW] at hp ⊢
      exact H₀.sub_mem hp w573381
    have := w192698.w382609.w130611 S w710571 v
    rwa [w428092, sub_add_cancel] at this
  have w604065 : (W + S.const K v).w440010 S.E W :=
    (w192698.w382609.w223748 S _ W).1 fun q e hq h0 =>
      (w192698.w382609.w223748 S W W).2 (fun _ _ _ h => h) q e hq fun p hp => h0 p (hsub hp)
  have w051032 : aeval (W + S.const K v).1.rep G ≠ 0 := fun h0 => w325820 (w604065 G e hG h0)
  obtain ⟨o, w, ho, hw⟩ := v294081.w940428 S.homogeneous W
  obtain ⟨o', w', ho', hw'⟩ := v294081.w940428 S.homogeneous (W + S.const K v)
  have hg : aeval w G ≠ 0 := by rwa [Ne, ← w184456 S (v294081.w627354 W) hw hG]
  have hg' : aeval w' G ≠ 0 := by rwa [Ne, ← w184456 S (v294081.w627354 _) hw' hG]
  set T := Algebra.adjoin S.E (Set.range w ∪ Set.range w' ∪ {(aeval w G * aeval w' G)⁻¹})
  obtain ⟨χ⟩ := w492346 S T (v835390 S
    (((Set.finite_range w).union (Set.finite_range w')).union (Set.finite_singleton _)))
  let w909964 : Fin (S.r + 1) → T := fun l => ⟨w l, Algebra.subset_adjoin (Or.inl (Or.inl ⟨l, rfl⟩))⟩
  let w127361 : Fin (S.r + 1) → T := fun l => ⟨w' l, Algebra.subset_adjoin (Or.inl (Or.inr ⟨l, rfl⟩))⟩
  let w769206 : T := ⟨_, Algebra.subset_adjoin (Or.inr rfl)⟩
  have e1 : ((aeval w909964 G : T) : K) = aeval w G := (w883088.w075495 T.val w909964 G).symm
  have e2 : ((aeval w127361 G : T) : K) = aeval w' G := (w883088.w075495 T.val w127361 G).symm
  have hunit : aeval w909964 G * aeval w127361 G * w769206 = 1 := Subtype.ext (by
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, e1, e2, Subalgebra.coe_one]
    exact mul_inv_cancel₀ (mul_ne_zero hg hg'))
  have hχ := congrArg χ hunit
  rw [map_mul, map_mul, map_one] at hχ
  have hc1 : χ (aeval w909964 G) ≠ 0 := fun h0 => by
    rw [h0, zero_mul, zero_mul] at hχ
    exact zero_ne_one hχ
  have w009678 : χ (aeval w127361 G) ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_mul] at hχ
    exact zero_ne_one hχ
  obtain ⟨J, w513829, hc⟩ := w192698.w382609.w255103 S T.val Subtype.val_injective χ
  obtain ⟨u, hu⟩ := w208111 S T.val Subtype.val_injective χ (x := w909964) ho
  have w527015 : (W, u) ∈ J := (w513829 W u).2 ⟨w909964, hw, hu⟩
  have w821335 : (W + S.const K v, u + v) ∈ J := by
    have := J.add_mem w527015 (hc v)
    rwa [Prod.mk_add_mk, w428092] at this
  have huv := w750300 S T.val Subtype.val_injective χ w513829 w821335 (x := w127361) (o := o') (Subtype.ext ho'.2.1) hw'
  refine ⟨u, ?_, ?_, ?_⟩
  · have hu' : u ∈ S.w213036 W := v294081.w068481 T.val Subtype.val_injective χ w909964 hw hu
    rwa [hW] at hu'
  · rw [Ne, w184456 S (v294081.w627354 u) hu hG, w883088.w075495]
    exact hc1
  · rw [Ne, w184456 S (v294081.w627354 _) huv hG, w883088.w075495]
    exact w009678

end

theorem w148037 (H : AddSubgroup (S.G.v294081 S.E))
    (hH : ∀ p : S.G.v294081 S.E, S.w785189 (H : Set (S.G.v294081 S.E)) p → p ∈ H) {d : ℕ}
    (hd : w835904 S (H : Set (S.G.v294081 S.E)) d) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] {Z : S.G.v294081 K}
    (w512847 : S.w785189 (H : Set (S.G.v294081 S.E)) Z) {b : Fin (S.r + 1)} {y : Fin (S.r + 1) → K}
    (hy : Z.v753664 y) (hb : S.ω.w402805 b y) (w522437 : (d : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y)))
    (H₀ : AddSubgroup (S.G.v294081 S.E)) (w004413 : S.w213036 Z = H₀) : v140306 H₀ := by
  intro m hm v w573381
  obtain ⟨K₀, Z₀, hgen, w428092⟩ := w192698.w382609.w057218 S Z
  have hloc : S.w213036 Z₀ = H₀ := by rw [← w004413, ← w428092, w192698.w382609.w052213]
  have h1 := w981183 S hloc m
  have h2 := w382057 S hgen hm h1
  have w994657 : S.w213036 (m • Z₀) = H₀ := by
    rw [← hloc]
    ext p
    exact ⟨fun hp => h1.trans hp, fun hp => h2.trans hp⟩
  obtain ⟨G, e, hG, w325820, w855606⟩ := w261796 S h2
  obtain ⟨u, hu, w690464, w211433⟩ := w159217 S w994657 hG w325820 w573381
  obtain ⟨a, ha, hau⟩ := w855606 u (w994657 ▸ hu) w690464
  obtain ⟨c, hc, hcu⟩ := w855606 (u + v) (w994657 ▸ H₀.add_mem hu w573381) w211433
  rw [hloc] at ha hc
  exact ⟨c - a, H₀.sub_mem hc ha, by rw [nsmul_sub, hcu, hau, add_sub_cancel_left]⟩

end w387988.w430892.w366495

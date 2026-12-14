module
public import P.M59692
public import P.M42547

@[expose] public section

noncomputable section
namespace w387988.w430892
namespace w775300
open MvPolynomial w591293

variable {S : w192698} {O : ValuationSubring S.E}

private def w499002 (hO : S.w966096 O) (j : Fin S.G.n) (l : Fin (S.r + 1)) :
    MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) O :=
  ∑ α ∈ (S.G.law j l).support, monomial α ⟨algebraMap S.k S.E ((S.G.law j l).coeff α), hO.1 j l α⟩

private theorem w376050 (hO : S.w966096 O) (j : Fin S.G.n) (l : Fin (S.r + 1)) :
    map O.subtype (w499002 hO j l) = map (algebraMap S.k S.E) (S.G.law j l) := by
  rw [w499002, map_sum]
  conv_rhs => rw [(S.G.law j l).as_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_monomial, map_monomial]
  rfl

private theorem w844342 (hO : S.w966096 O) (j : Fin S.G.n) (l : Fin (S.r + 1)) :
    (map (IsLocalRing.residue O) (w499002 hO j l)).totalDegree ≤ (S.G.law j l).totalDegree := by
  refine (Finset.sup_mono (support_map_subset _ _)).trans ?_
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree hα)

private theorem w690259 (hO : S.w966096 O) (j : Fin S.G.n) (l : Fin (S.r + 1))
    (x : Fin (S.r + 1) ⊕ Fin (S.r + 1) → S.E) (hx : ∀ i, x i ∈ O) :
    aeval x (S.G.law j l) ∈ O ∧
      eval (fun i => reduce O (x i)) (map (IsLocalRing.residue O) (w499002 hO j l)) =
        reduce O (aeval x (S.G.law j l)) := by
  set x' : Fin (S.r + 1) ⊕ Fin (S.r + 1) → O := fun i => ⟨x i, hx i⟩
  have w107972 : aeval x (S.G.law j l) = (eval x' (w499002 hO j l) : S.E) := by
    have h := eval₂_comp_left O.subtype (RingHom.id O) x' (w499002 hO j l)
    rw [RingHom.comp_id] at h
    rw [aeval_def, eval₂_eq_eval_map, ← w376050 hO, eval_map]
    exact h.symm
  have w418967 : (fun i => reduce O (x i)) = IsLocalRing.residue O ∘ x' := funext fun i => w014331 O (hx i)
  refine ⟨w107972 ▸ (eval x' (w499002 hO j l)).2, ?_⟩
  rw [w107972, w744838, w418967, eval_map]
  have h := eval₂_comp_left (IsLocalRing.residue O) (RingHom.id O) x' (w499002 hO j l)
  rw [RingHom.comp_id] at h
  exact h.symm

private theorem w309423 {a : S.E} (ha : a ∈ O) :
    O.valuation a = 1 ↔ reduce O a ≠ 0 := by
  rw [Ne, w582239 O ha, not_lt]
  exact ⟨fun h => h.ge, fun h => le_antisymm ((O.valuation_le_one_iff a).2 ha) h⟩

private theorem w963481 {e : Fin (S.r + 1) → S.E} (he : S.v661921 O e) (t : S.E)
    (ht : ∀ l, t * e l ∈ O) (l : Fin (S.r + 1)) (hl : O.valuation (t * e l) = 1) : O.valuation t = 1 := by
  obtain ⟨he, o, -, ho⟩ := he
  have h1 : O.valuation t ≤ 1 := by
    have h := (O.valuation_le_one_iff _).2 (ht o)
    rwa [map_mul, ho, mul_one] at h
  refine le_antisymm h1 (not_lt.1 fun h => ?_)
  have h2 : O.valuation (t * e l) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (he l))) h
  exact h2.ne hl

private theorem w953092 {e : Fin (S.r + 1) → S.E} (he : S.v661921 O e) {t : S.E}
    (ht : O.valuation t = 1) : S.v661921 O (t • e) := by
  obtain ⟨he, o, ho, w615261⟩ := he
  have w686547 : t ∈ O := (O.valuation_le_one_iff t).1 ht.le
  refine ⟨fun l => mul_mem w686547 (he l), o, ho, ?_⟩
  change O.valuation (t * e o) = 1
  rw [map_mul, ht, w615261, one_mul]

private theorem w807959 {p : S.G.v294081 S.E} {x : Fin (S.r + 1) → S.E} (hx : p.v753664 x) {t : S.E} (ht : t ≠ 0) :
    p.v753664 (t • x) := by
  obtain ⟨h0, hp⟩ := hx
  refine ⟨smul_ne_zero ht h0, ?_⟩
  rw [← hp, Projectivization.mk_eq_mk_iff']
  exact ⟨t, rfl⟩

private theorem w354084 {p : S.G.v294081 S.E} {x y : Fin (S.r + 1) → S.E} (hx : p.v753664 x) (hy : p.v753664 y) :
    ∃ t : S.E, t ≠ 0 ∧ t • x = y := by
  obtain ⟨hx0, hx⟩ := hx
  obtain ⟨hy0, hy⟩ := hy
  obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' S.E y x hy0 hx0).1 (hy.trans hx.symm)
  refine ⟨t, fun h => hy0 ?_, ht⟩
  rw [← ht, h, zero_smul]

private theorem w526450 {t : S.E} (ht : t ∈ O) {x : Fin (S.r + 1) → S.E} (hx : ∀ l, x l ∈ O) :
    (fun l => reduce O ((t • x) l)) = reduce O t • fun l => reduce O (x l) :=
  funext fun l => w524716 O ht (hx l)

private theorem w733901 (x y : Fin (S.r + 1) → S.E) :
    Sum.elim (fun l => reduce O (x l)) (fun l => reduce O (y l)) = fun i => reduce O (Sum.elim x y i) := by
  funext i
  cases i <;> rfl

theorem w732624 (S : w192698) (O : ValuationSubring S.E) (hO : S.w966096 O)
    (H H₁ : AddSubgroup (S.G.v294081 S.E)) (hH : ∀ p, p ∈ H ↔ S.Integral O p)
    (w803135 : ∀ p ∈ H, ∀ q ∈ H, p - q ∈ H₁ ↔ S.v154270 O p q) :
    ∃ (law : Fin S.G.n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) (IsLocalRing.ResidueField O))
      (c : w725540 law (H ⧸ H₁.addSubgroupOf H)), (∀ j l, (law j l).totalDegree ≤ (S.G.law j l).totalDegree) ∧
        ∀ v x, c.Has v x ↔
        ∃ p : H, (p : H ⧸ H₁.addSubgroupOf H) = v ∧ ∃ y, (p : S.G.v294081 S.E).v753664 y ∧ S.v661921 O y ∧
          x = fun l => reduce O (y l) := by
  have w666730 : ∀ {a b : Fin (S.r + 1) → S.E}, (∀ l, a l ∈ O) → (∀ l, b l ∈ O) → ∀ i, Sum.elim a b i ∈ O := by
    rintro a b ha hb (i | i)
    exacts [ha i, hb i]
  refine ⟨fun j l => map (IsLocalRing.residue O) (w499002 hO j l),
    { Has := fun v x => ∃ p : H, (p : H ⧸ H₁.addSubgroupOf H) = v ∧ ∃ y, (p : S.G.v294081 S.E).v753664 y ∧
        S.v661921 O y ∧ x = fun l => reduce O (y l)
      w345183 := ?_, ne_zero := ?_, w539326 := ?_, ext := ?_, complete := ?_, sound := ?_ },
    fun j l => w844342 hO j l, fun v x => Iff.rfl⟩
  · intro v
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective v
    obtain ⟨y, hy, hyp⟩ := (hH p).1 p.2
    exact ⟨_, p, rfl, y, hy, hyp, rfl⟩
  · rintro v x ⟨p, -, y, -, ⟨w598112, o, -, ho⟩, rfl⟩ h
    exact (w309423 (w598112 o)).1 ho (congrFun h o)
  · rintro v x y ⟨p, rfl, a, hpa, ha, rfl⟩
    constructor
    · rintro ⟨q, hq, b, hqb, hb, rfl⟩
      have hpq : S.v154270 O p q := by
        rw [← w803135 p p.2 q q.2]
        have h := QuotientAddGroup.eq_iff_sub_mem.1 hq.symm
        simpa [AddSubgroup.mem_addSubgroupOf] using h
      obtain ⟨x', y', w031730, w408655, hx', hxy'⟩ := hpq
      have w452849 : ∀ l, y' l ∈ O := fun l => by
        have h1 : x' l - y' l ∈ O := (O.valuation_le_one_iff _).1 (hxy' l).le
        simpa using O.sub_mem (hx'.1 l) h1
      have w418967 : ∀ l, reduce O (x' l) = reduce O (y' l) := fun l =>
        (w437367 O (hx'.1 l) (w452849 l)).2 (hxy' l)
      obtain ⟨t, -, rfl⟩ := w354084 hpa w031730
      obtain ⟨s, -, rfl⟩ := w354084 hqb w408655
      obtain ⟨o, -, ho⟩ := hx'.2
      have ht : O.valuation t = 1 := w963481 ha t hx'.1 o ho
      have hs : O.valuation s = 1 := w963481 hb s w452849 o
        ((w309423 (w452849 o)).2
          (w418967 o ▸ (w309423 (hx'.1 o)).1 ho))
      have w686547 : t ∈ O := (O.valuation_le_one_iff t).1 ht.le
      have w290170 : s ∈ O := (O.valuation_le_one_iff s).1 hs.le
      have ht' := (w309423 w686547).1 ht
      have hs' := (w309423 w290170).1 hs
      refine ⟨(reduce O s)⁻¹ * reduce O t, mul_ne_zero (inv_ne_zero hs') ht', funext fun l => ?_⟩
      have h := w418967 l
      change reduce O (t * a l) = reduce O (s * b l) at h
      rw [w524716 O w686547 (ha.1 l), w524716 O w290170 (hb.1 l)] at h
      change reduce O (b l) = (reduce O s)⁻¹ * reduce O t * reduce O (a l)
      rw [mul_assoc, h, ← mul_assoc, inv_mul_cancel₀ hs', one_mul]
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨u, hu, rfl⟩ := w833089 O hc
      have w204069 : u ∈ O := (O.valuation_le_one_iff u).1 hu.le
      have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu; exact zero_ne_one hu
      exact ⟨p, rfl, u • a, w807959 hpa hu0, w953092 ha hu, (w526450 w204069 ha.1).symm⟩
  · rintro v w x ⟨p, rfl, a, hpa, ha, rfl⟩ ⟨q, rfl, b, hqb, hb, hab⟩
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_sub,
      w803135 p p.2 q q.2]
    exact ⟨a, b, hpa, hqb, ha, fun l => (w437367 O (ha.1 l) (hb.1 l)).1 (congrFun hab l)⟩
  · rintro v w x y ⟨p, rfl, a, hpa, ha, rfl⟩ ⟨q, rfl, b, hqb, hb, rfl⟩
    obtain ⟨j, hj, o, -, ho⟩ := hO.2.2 p q a b hpa hqb ha hb
    refine ⟨j, o, ?_⟩
    rw [w733901, (w690259 hO j o _ (w666730 ha.1 hb.1)).2]
    exact (w309423 (hj o)).1 ho
  · rintro v w x y ⟨p, rfl, a, hpa, ha, rfl⟩ ⟨q, rfl, b, hqb, hb, rfl⟩ j l hjl
    have hmem : ∀ l, aeval (Sum.elim a b) (S.G.law j l) ∈ O := fun l =>
      (w690259 hO j l _ (w666730 ha.1 hb.1)).1
    have w418967 : ∀ l, eval (Sum.elim (fun l => reduce O (a l)) fun l => reduce O (b l))
        (map (IsLocalRing.residue O) (w499002 hO j l)) = reduce O (aeval (Sum.elim a b) (S.G.law j l)) :=
      fun l => by rw [w733901, (w690259 hO j l _ (w666730 ha.1 hb.1)).2]
    change eval _ (map (IsLocalRing.residue O) (w499002 hO j l)) ≠ 0 at hjl
    rw [w418967 l] at hjl
    have w573381 := (w309423 (hmem l)).2 hjl
    have w333658 : aeval (Sum.elim a b) (S.G.law j l) ≠ 0 := fun h => by
      rw [h, map_zero] at w573381
      exact zero_ne_one w573381
    have hpq : ((p : S.G.v294081 S.E) - q).v753664 fun l => aeval (Sum.elim a b) (S.G.law j l) :=
      S.G.sound S.E p.1 q.1 a b hpa hqb j l w333658
    obtain ⟨e, hpe, he⟩ := (hH _).1 (sub_mem p.2 q.2)
    obtain ⟨t, -, w285409⟩ := w354084 hpe hpq
    have hz : ∀ l, t * e l = aeval (Sum.elim a b) (S.G.law j l) := fun l => congrFun w285409 l
    have ht : O.valuation t = 1 := w963481 he t (fun l => (hz l) ▸ hmem l) l ((hz l) ▸ w573381)
    refine ⟨p - q, QuotientAddGroup.mk_sub _ _ _, _, by rw [AddSubgroup.coe_sub]; exact hpq,
      w285409 ▸ w953092 he ht, funext fun l => w418967 l⟩

end w775300
end w387988.w430892

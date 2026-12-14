import Mathlib.Data.Nat.Prime.Factorial
import P.M24645

section

open w403962.w864268 w403962.v724242
namespace w595962

open CategoryTheory AlgebraicGeometry MonObj

variable {O R T : Type} [CommRing O] [CommRing R] [CommRing T] {G : Over (Spec (.of O))}
    {C : Affine.w872641 G.hom}
  {a : O →+* R} {b : O →+* T} {P Q : w911320 a ⟶ G} {u v o : C.R →+* R}

variable (C) in
def w375031 (P : w911320 a ⟶ G) (u : C.R →+* R) : Prop :=
  P.left = Affine.w155758 u ≫ C.ι

theorem w375031.v846329 (h : w375031 C P u) : u.comp (algebraMap O C.R) = a :=
  Affine.w529677 (by
    rw [Affine.w777247, ← C.comp, ← Category.assoc, ← h]
    exact Over.w P)

theorem w375031.v633342 (h : w375031 C P u) (h' : w375031 C P v) : u = v :=
  Affine.w905585 C.ι (h.symm.trans h')

theorem w375031.eq (h : w375031 C P u) (h' : w375031 C Q u) : P = Q :=
  Over.OverMorphism.ext (h.trans h'.symm)

theorem w375031.map (h : w375031 C P u) (ψ : R →+* T) (e : ψ.comp a = b) :
    w375031 C (w376987 ψ e ≫ P) (ψ.comp u) := by
  change Affine.w155758 ψ ≫ P.left = _
  rw [Affine.w777247, Category.assoc]
  exact congrArg _ h

theorem w375031.congr (h : w375031 C P u) (e : P = Q) : w375031 C Q u := e ▸ h

theorem w375031.lift {ψ : R →+* T} {e : ψ.comp a = b} {w : C.R →+* T} (h : w375031 C
    (w376987 ψ e ≫ P) w)
    (w020667 : Function.Surjective ψ) (nil : ∀ x, ψ x = 0 → x * x = 0) : ∃ u, w375031 C P u :=
  Affine.w868758 C.ι _ (by
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap ψ) := by
      rw [range_comap_of_surjective _ _ w020667]
      exact fun x hx => (p.2.mem_or_mem (nil x hx ▸ zero_mem _)).elim id id
    exact ⟨Affine.w155758 w q, (congrArg (fun f => f q) h.symm :)⟩)

private theorem w135972 (e : u.comp (algebraMap O C.R) = a) :
    ∃ P : w911320 a ⟶ G, w375031 C P u :=
  ⟨Over.homMk (Affine.w155758 u ≫ C.ι) (by
    rw [Category.assoc, C.comp, ← Affine.w777247, e]
    rfl), rfl⟩

def w756659 (J : Ideal R) : Subring (Fin 3 → R) where
  carrier := {x | ∀ i, x i - x 1 ∈ J}
  mul_mem' hx hy i := Ideal.mul_sub_mul_mem J (hx i) (hy i)
  one_mem' i := by simp
  add_mem' hx hy i := by simpa only [Pi.add_apply, add_sub_add_comm] using add_mem (hx i) (hy i)
  zero_mem' i := by simp
  neg_mem' hx i := by simpa only [Pi.neg_apply, neg_sub_neg, neg_sub] using neg_mem (hx i)

def w177020 {J : Ideal R} (w513829 : ∀ x ∈ J, ∀ y ∈ J, x * y = 0) : w756659 J →+* R where
  toFun x := x.1 0 - x.1 1 + x.1 2
  map_one' := by simp
  map_mul' x y := by
    simp only [Subring.coe_mul, Pi.mul_apply]
    linear_combination -w513829 _ (x.2 0) _ (y.2 2) - w513829 _ (x.2 2) _ (y.2 0)
  map_zero' := by simp
  map_add' x y := by
    simp only [Subring.coe_add, Pi.add_apply]
    ring

theorem w240708 {J : Ideal R} (w513829 : ∀ x ∈ J, ∀ y ∈ J, x * y = 0) {u v o : T →+* R}
    (hu : u.comp b = o.comp b)
    (w573381 : v.comp b = o.comp b) (hu' : ∀ x, u x - o x ∈ J) (hv' : ∀ x, v x - o x ∈ J) :
    ∃ (S : Type) (_ : CommRing S) (π₀ π₁ π₂ σ : S →+* R) (U V : T →+* S), V.comp b = U.comp b ∧
      Function.Surjective π₁ ∧ (∀ x, π₁ x = 0 → x * x = 0) ∧ (∀ x, σ x = π₀ x - π₁ x + π₂ x) ∧
      π₀.comp U = u ∧ π₁.comp U = o ∧ π₂.comp U = o ∧ π₀.comp V = o ∧ π₁.comp V = o ∧
        π₂.comp V = v := by
  let π : Fin 3 → w756659 J →+* R :=
    fun i => (Pi.evalRingHom (fun _ => R) i).comp (w756659 J).subtype
  refine ⟨w756659 J, inferInstance, π 0, π 1, π 2, w177020 w513829,
    (RingHom.pi ![u, o, o]).codRestrict _ fun x i => by fin_cases i <;> simp [hu' x],
    (RingHom.pi ![o, o, v]).codRestrict _ fun x i => by fin_cases i <;> simp [hv' x],
    RingHom.ext fun x => Subtype.ext (funext fun i => ?_), fun x => ⟨⟨fun _ => x, fun i => by
      simp⟩, rfl⟩,
    fun x hx => ?_, fun _ => rfl, RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl,
      RingHom.ext fun _ => rfl,
    RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl, RingHom.ext fun _ => rfl⟩
  · fin_cases i
    exacts [(RingHom.congr_fun hu x).symm, rfl, RingHom.congr_fun w573381 x]
  · have m := fun i => x.2 i
    simp only [show x.1 1 = 0 from hx, sub_zero] at m
    exact Subtype.ext (funext fun i => w513829 _ (m i) _ (m i))

variable [GrpObj G]

theorem w375031.mul {J : Ideal R} (w513829 : ∀ x ∈ J, ∀ y ∈ J,
    x * y = 0) (ho : w375031 C (1 : w911320 a ⟶ G) o)
    (hu : w375031 C P u) (w573381 : w375031 C Q v) (hu' : ∀ x, u x - o x ∈ J) (hv' : ∀ x,
      v x - o x ∈ J) :
    ∃ w, w375031 C (P * Q) w ∧ ∀ x, w x = u x - o x + v x := by
  obtain ⟨S, _, π₀, π₁, π₂, σ, U, V, k, w020667, nil, hσ, u₀, u₁, w188269, v₀, v₁, v₂⟩ := w240708 w513829
    (hu.v846329.trans ho.v846329.symm)
      (w573381.v846329.trans ho.v846329.symm) hu' hv'
  obtain ⟨P', hP⟩ := w135972 (u := U) rfl
  obtain ⟨Q', hQ⟩ := w135972 k
  have e : ∀ (ψ : S →+* R) {P Q : w911320 a ⟶ G} {u v}, w375031 C P u →
    w375031 C Q v →
      ψ.comp U = u → ψ.comp V = v → ∃ s, w376987 ψ s ≫ (P' * Q') = P * Q := by
    rintro ψ P Q _ _ hu w573381 rfl rfl
    exact ⟨hu.v846329, by rw [comp_mul, (hP.map ψ _).eq hu, (hQ.map ψ _).eq w573381]⟩
  obtain ⟨s₀, e₀⟩ := e π₀ hu ho u₀ v₀
  obtain ⟨s₁, e₁⟩ := e π₁ ho ho u₁ v₁
  obtain ⟨s₂, e₂⟩ := e π₂ ho w573381 w188269 v₂
  simp only [RingHom.ext_iff, RingHom.comp_apply] at u₀ u₁ w188269 v₀ v₁ v₂
  obtain ⟨s₃, e₃⟩ := e σ hu w573381 (RingHom.ext fun x => by simp [*]) (RingHom.ext fun x => by simp [*])
  rw [_root_.mul_one] at e₀ e₁
  rw [_root_.one_mul] at e₂
  obtain ⟨W, hW⟩ := (ho.congr e₁.symm).lift w020667 nil
  refine ⟨_, (hW.map _ s₃).congr e₃, fun x => ?_⟩
  rw [hu.v633342 ((hW.map _ s₀).congr e₀), ho.v633342 ((hW.map _ s₁).congr e₁),
    w573381.v633342 ((hW.map _ s₂).congr e₂)]
  exact hσ _

theorem w375031.pow {J : Ideal R} (w513829 : ∀ x ∈ J, ∀ y ∈ J,
    x * y = 0) (ho : w375031 C (1 : w911320 a ⟶ G) o)
    (hu : w375031 C P u) (hu' : ∀ x, u x - o x ∈ J) (n : ℕ) :
    ∃ w, w375031 C (P ^ n) w ∧ ∀ x, w x - o x = n * (u x - o x) := by
  induction n with
  | zero => exact ⟨o, pow_zero P ▸ ho, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw, hw'⟩ := ih
    obtain ⟨w', k, k'⟩ := ho.mul w513829 hw hu (fun x => hw' x ▸ J.mul_mem_left _ (hu' x)) hu'
    exact ⟨w', pow_succ P n ▸ k, fun x => by rw [k', hw']; push_cast; ring⟩

theorem w209456 [IsProper G.hom] [IsLocalRing R] {n : ℕ} (hn : IsUnit (n : R))
    (hP : P ^ n = 1)
    (red : w376987 (IsLocalRing.residue R) rfl ≫ P = 1) : P = 1 := by
  obtain ⟨_, -, C, hC⟩ := Affine.w949335 G.hom
  obtain ⟨j, hj⟩ := hC ((1 : w911320 a ⟶ G).left (IsLocalRing.closedPoint R))
  obtain ⟨o, ho⟩ : ∃ o, w375031 (C j) (1 : w911320 a ⟶ G) o :=
    Affine.w513767 _ _ hj
  have ho' := ho.map (IsLocalRing.residue R) rfl
  rw [comp_one, ← red] at ho'
  obtain ⟨u, hu⟩ : ∃ u, w375031 (C j) P u :=
    Affine.w513767 _ _ (by
    rw [← IsLocalRing.comap_closedPoint (IsLocalRing.residue R)]
    exact ⟨_, (congrArg (fun f => f (IsLocalRing.closedPoint _)) ho'.symm :)⟩)
  let I := Ideal.span (Set.range fun l => u ((C j).x l) - o ((C j).x l))
  have mem : ∀ x, u x - o x ∈ I := fun x => by
    induction (C j).gen.ge (Algebra.mem_top (x := x)) using Algebra.adjoin_induction with
    | mem x hx => exact hx.elim fun l e => e ▸ Ideal.subset_span ⟨l, rfl⟩
    | algebraMap r =>
      exact Ideal.Quotient.eq.1
        (congrArg _ (RingHom.congr_fun (hu.v846329.trans ho.v846329.symm) r))
    | add x y _ _ hx hy => simpa only [map_add, add_sub_add_comm] using add_mem hx hy
    | mul x y _ _ hx hy => simpa only [map_mul] using Ideal.mul_sub_mul_mem I hx hy
  let π := Ideal.Quotient.mk (I * I)
  have h₁ := ho.map π rfl
  rw [comp_one] at h₁
  obtain ⟨w, hw, hw'⟩ := h₁.pow (J := I.map π) (fun x hx y hy => by
    simpa [← Ideal.map_mul, π] using Ideal.mul_mem_mul hx hy) (hu.map π rfl)
    (fun x => (map_sub π _ _).symm ▸ Ideal.mem_map_of_mem π (mem x)) n
  rw [← comp_pow, hP, comp_one] at hw
  have bot : I = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I I
    (Submodule.fg_span (Set.finite_range _)) (Ideal.span_le.2 (by
      rintro _ ⟨l, rfl⟩
      have := hw' ((C j).x l)
      rw [hw.v633342 h₁, sub_self, ← map_natCast π, eq_comm, (hn.map π).mul_right_eq_zero,
        sub_eq_zero] at this
      exact Ideal.Quotient.eq.1 this)) (Ideal.span_le.2 (by
      rintro _ ⟨l, rfl⟩
      rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
      exact Ideal.Quotient.eq.1 (RingHom.congr_fun ((hu.map _ rfl).v633342 ho') _)))
  exact hu.eq ((RingHom.ext fun x => sub_eq_zero.1 ((bot ▸ mem x :) : _ ∈ (⊥ : Ideal R)) : u = o) ▸
    ho)

end w595962

end

section

open w403962.w864268 w403962.v724242 w403962.v227629
namespace w595962

open CategoryTheory AlgebraicGeometry MonObj Obj

variable {K : w158202} [NumberField K]

noncomputable abbrev w461946 (w : w745039 K) : ValuationSubring K :=
  (w.valuation K).valuationSubring

def w531524 (A : w440208 K) (w : w745039 K) : Prop :=
  ∃ G : Grp (Over (Spec (.of (w461946 w)))), IsProper G.X.hom ∧
    Nonempty (Grp.mk A.X ≅ (Over.pullback (w134788 (w461946 w).subtype)).mapGrp.obj G)

def w947985 : Prop :=
  ∀ (K : w158202) [NumberField K] (A : w440208 K) (w : w745039 K),
  w531524 A w → w145920 A w

noncomputable def v942309 {p : ℕ} [Fact p.Prime] (e : w687479 →+* PadicAlgCl p) :
    ValuationSubring w687479 :=
  ((NormedField.valuation (K := PadicAlgCl p)).comap e).valuationSubring

theorem w584839 {p : ℕ} [Fact p.Prime] {e : w687479 →+* PadicAlgCl p} {z : w687479} :
    z ∈ v942309 e ↔ ‖e z‖ ≤ 1 := Iff.rfl

private theorem w975684 {p : ℕ} [Fact p.Prime] {e : w687479 →+* PadicAlgCl p}
    {z : v942309 e} :
    z ∈ IsLocalRing.maximalIdeal (v942309 e) ↔ ‖e z‖ < 1 :=
  Valuation.mem_maximalIdeal_iff _ _

omit [NumberField K] in
theorem w220763 {O : ValuationSubring K} {A : w440208 K}
    {G : Grp (Over (Spec (.of O)))} [IsProper G.X.hom]
    (φ : Grp.mk A.X ≅ (Over.pullback (w134788 O.subtype)).mapGrp.obj G)
      {R : ValuationSubring w687479} {a : O →+* R}
    (ha : R.subtype.comp a = (algebraMap K w687479).comp O.subtype) :
    ∃ j : (w911320 a ⟶ G.X) →* (w911320 (algebraMap K w687479) ⟶ A.X), Function.Bijective j ∧
      ∀ (ρ : R →+* R) (g : w687479 →+* w687479) h h', R.subtype.comp ρ = g.comp R.subtype →
        ∀ x, j (w376987 ρ h ≫ x) = w376987 g h' ≫ j x := by
  let adj := Over.mapPullbackAdj (w134788 O.subtype)
  let κ : (Over.map (w134788 O.subtype)).obj (w911320 (algebraMap K w687479)) ⟶ w911320
    a :=
    Over.homMk (w134788 R.subtype) ((Affine.w777247 _ _).symm.trans
      ((congrArg Affine.w155758 ha).trans (Affine.w777247 _ _)))
  have : IsDominant (w134788 R.subtype) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
    (((RingHom.injective_iff_ker_eq_bot _).1 R.subtype_injective).le.trans bot_le)⟩
  have bij : Function.Bijective fun x : w911320 a ⟶ G.X => κ ≫ x := by
    refine ⟨fun x y e => ?_, fun P => ?_⟩
    · exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated (X := Spec (.of R)) G.X.hom
        ((Over.w x).trans (Over.w y).symm) (w134788 R.subtype) (congrArg (·.left) e))
    · have w : P.left ≫ G.X.hom = Affine.w155758 (R.subtype.comp a) :=
        (Over.w P).trans ((Over.w κ).symm.trans (Affine.w777247 _ _).symm)
      obtain ⟨Q, hQ⟩ := Affine.w785114 G.X.hom R a P.left w
      obtain ⟨a', ha'⟩ := Affine.w737231 (Q ≫ G.X.hom)
      have w' : Affine.w155758 (R.subtype.comp a') = Affine.w155758 (R.subtype.comp a) := by
        rw [← w, hQ, Affine.w777247, ← ha']
        exact (Category.assoc _ _ _).symm
      obtain rfl : a' = a :=
        RingHom.ext fun z =>
        R.subtype_injective (RingHom.congr_fun (Affine.w529677 w') z)
      exact ⟨Over.homMk Q ha', Over.OverMorphism.ext hQ.symm⟩
  refine ⟨MonoidHom.mk' (fun x => adj.homEquiv _ _ (κ ≫ x) ≫ φ.inv.hom.hom) fun x y => ?_,
    ((Grp.forget _).mapIso φ).symm.homToEquiv.bijective.comp
      ((adj.homEquiv _ _).bijective.comp bij),
    fun ρ g h h' e x => ?_⟩
  · simp only [Adjunction.homEquiv_unit, comp_mul, Functor.map_mul]
    exact mul_comp _ _ φ.inv.hom.hom
  · have : κ ≫ w376987 ρ h = (Over.map _).map (w376987 g h') ≫ κ :=
      Over.OverMorphism.ext ((Affine.w777247 _ _).symm.trans
        ((congrArg Affine.w155758 e).trans (Affine.w777247 _ _)))
    simp only [MonoidHom.mk'_apply]
    rw [← Category.assoc κ, this, Category.assoc, adj.homEquiv_naturality_left]
    exact Category.assoc _ _ _

theorem w150752 : w947985 := by
  rintro K _ A w ⟨G, _, ⟨φ⟩⟩ g ⟨E, hg⟩ n P hn hP
  simp only [w762857, pow_one] at hg
  have hw : w = w877358.w980628 (E.e.comp (algebraMap K w687479)) := by
    ext z
    exact E.above z
  let a : w461946 w →+* v942309 E.e :=
    ((algebraMap K w687479).comp (w461946 w).subtype).codRestrict _ fun z =>
    (w877358.w309306 (E.e.comp (algebraMap K w687479))).1 (hw ▸ z.2)
  let ρ : v942309 E.e →+* v942309 E.e :=
    ((g.1 : w687479 →+* w687479).comp (v942309 E.e).subtype).codRestrict _ fun z => by
    simpa using add_mem (w584839.2 (hg z z.2).le) z.2
  have hρ : ρ.comp a = a := RingHom.ext fun z => Subtype.ext (g.2 _ z.1.2)
  obtain ⟨j, ⟨inj, w020667⟩, nat⟩ := w220763 φ (a := a) rfl
  obtain ⟨x, hx⟩ := w020667 P.w361092
  have e : j (w376987 ρ hρ ≫ x / x) = (g • P - P).w361092 := by
    rw [map_div, nat ρ g.1 hρ (w001536 g) rfl, hx]
    rfl
  have one := w209456 (P := w376987 ρ hρ ≫ x / x) (n := n)
    (by_contra fun u => hn ((E.above _).2 (by simpa using w975684.1 u)))
    (inj (by
      rw [map_pow, e, map_one]
      change n • (g • P - P) = 0
      rw [smul_sub, smul_comm, hP, smul_zero, sub_zero]))
    (by
      rw [GrpObj.comp_div, div_eq_one, ← Category.assoc]
      exact congrArg (· ≫ x) (Over.OverMorphism.ext ((Affine.w777247 _ _).symm.trans
        (congrArg Affine.w155758 (RingHom.ext fun z =>
        Ideal.Quotient.eq.2 (w975684.2 (hg z z.2)))))))
  rw [one, map_one] at e
  exact sub_eq_zero.1 e.symm

end w595962

end

section

open w403962.w864268 w403962.v724242 w403962.v227629
namespace w595962

open NumberField

def w207489 : Prop := ∀ (K : w158202) [NumberField K] (X : w440208 K),
  (∃ n, ∀ (w : w745039 K) (E : w758628 w), n < E.p → w145920 X w) ∧
    ∃ S : Finset (w745039 K), ∀ w ∉ S, w145920 X w

theorem w093269 {K : w158202} {w : w745039 K} (E : w758628 w) (n : ℕ) :
    w267244 w n ↔ E.p ∣ n := by
  rw [w267244, E.above, show ((((n : ℤ) : 𝓞 K) : K) : w687479) = (n : ℤ) from map_intCast
    (algebraMap (𝓞 K) w687479) n,
    map_intCast, w877358.w905357, Padic.norm_intCast_lt_one_iff,
      Int.natCast_dvd_natCast]

theorem w143598 : w207489 := by
  intro K _ X
  obtain ⟨m, hm⟩ := Affine.w911322 K ⟨X.X, X.grp, X.proper, X.integral⟩
  have key : ∀ w : w745039 K, ¬ w267244 w m.factorial → w145920 X w :=
    fun w hw g ⟨E, hg⟩ n P hn hP =>
    w511088.ext (hm E.p E.e (not_le.1 fun le =>
      hw ((w093269 E _).2 (Nat.dvd_factorial E.prime.1.pos le))) n
      (E.prime.1.coprime_iff_not_dvd.2 (mt (w093269 E n).2 hn)).symm g.1
      (by rintro _ ⟨z, rfl⟩; exact g.2 z z.2) hg P.w361092 hP)
  have fin := Ideal.finite_factors (I := Ideal.span {((m.factorial : ℤ) : 𝓞 K)}) (by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast m.factorial_ne_zero)
  exact ⟨⟨m, fun w E lt => key w fun d => (E.prime.1.dvd_factorial.1 ((w093269 E _).1 d)).not_gt lt⟩,
    fin.toFinset, fun w hw => key w fun d => hw (fin.mem_toFinset.2 (Ideal.dvd_span_singleton.2 d))⟩

end w595962

end

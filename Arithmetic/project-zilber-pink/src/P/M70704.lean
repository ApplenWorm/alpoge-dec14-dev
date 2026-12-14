import P.M74626
import P.M90393
import P.M98524

set_option autoImplicit false
noncomputable section
namespace w581521.w167885
open Polynomial IntermediateField

theorem v212333 {R : Type} [Ring R] {S T : Subring R} {a : R} (h : a ∈ S) : a ∈ S ⊔ T := le_sup_left (a := S) h
theorem v836320 {R : Type} [Ring R] {S T : Subring R} {a : R} (h : a ∈ T) : a ∈ S ⊔ T := le_sup_right (a := S) h
theorem w119897 (c : w340002) : IsAlgebraic ℚ c.1 := mem_algebraicClosure_iff.1 c.2
theorem w795168 (σ : ℂ ≃+* ℂ) {a : ℂ} (h : IsAlgebraic ℚ a) : IsAlgebraic ℚ (σ a) := h.algHom σ.toRingHom.toRatAlgHom
theorem w288477 (V : ValuationSubring ℂ) (A : Finset w340002) : ∃ a : w340002, a.1 ∈ V ∧ a.1 ∈ adjoin ℚ (Subtype.val '' (A : Set w340002)) ∧
    ∀ σ : ℂ ≃+* ℂ, σ a = a → ∀ c ∈ A, σ c = c := by
  haveI : Finite (Subtype.val '' (A : Set w340002)) := A.finite_toSet.image _
  haveI : FiniteDimensional ℚ (adjoin ℚ (Subtype.val '' (A : Set w340002))) :=
    finiteDimensional_adjoin (by rintro _ ⟨c, -, rfl⟩; exact (w119897 c).isIntegral)
  generalize e : adjoin ℚ (Subtype.val '' (A : Set w340002)) = K at *
  obtain ⟨z, hz⟩ := Field.exists_primitive_element ℚ K
  let a : w340002 := ⟨z, mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic z).algHom K.val)⟩
  have k : ∀ σ : ℂ ≃+* ℂ, σ z = z → ∀ c ∈ A, σ c = c := fun σ h c m =>
    DFunLike.congr_fun (algHom_ext_of_eq_adjoin ℚ hz.symm (φ₁ := (σ.toRingHom.toRatAlgHom.comp K.val).comp (val ⊤))
      (φ₂ := K.val.comp (val ⊤)) fun x hx => by rw [Set.mem_singleton_iff] at hx; subst hx; exact h)
      ⟨⟨c, e ▸ subset_adjoin _ _ ⟨c, m, rfl⟩⟩, mem_top⟩
  exact (V.mem_or_inv_mem z).elim (fun m => ⟨a, m, z.2, k⟩) fun m => ⟨a⁻¹, m, inv_mem z.2, fun σ h =>
    k σ (inv_injective ((map_inv₀ σ _).symm.trans h))⟩
theorem w702239 {O : Type} [CommRing O] [IsLocalRing O] {p q : ℕ} (n : ¬ IsUnit (p : O)) (c : q.Coprime p) : IsUnit (q : O) := by
  obtain ⟨a, b, e⟩ := c.cast (R := O)
  exact isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_right fun u => n (isUnit_of_mul_isUnit_right u))
theorem w597381 (O : ValuationSubring w340002) {p : ℕ} (hp : p.Prime) (n : ¬ IsUnit (p : O)) {c : O} (c0 : c ≠ 0) : ∃ j, c ∣ (p : O) ^ j := by
  obtain ⟨m, m0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ w340002).2 (Algebra.IsAlgebraic.isAlgebraic c.1⁻¹)).exists_integral_multiple
  obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.tower_top (A := O))
  obtain ⟨j, q, u, e'⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.2 m0) p hp.ne_one
  have : c ∣ (m : O) := ⟨w, Subtype.ext (by
    have : c.1 ≠ 0 := fun e => c0 (Subtype.ext e)
    push_cast
    rw [show w.1 = _ from e, zsmul_eq_mul]; field_simp)⟩
  refine ⟨j, (w702239 n (hp.coprime_iff_not_dvd.2 u).symm).dvd_mul_right.1 (this.trans ?_)⟩
  exact_mod_cast (e' ▸ map_dvd (Int.castRingHom O) (Int.dvd_natAbs.2 dvd_rfl) : (m : O) ∣ ((p ^ j * q : ℕ) : ℤ))
theorem w074967 {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] {q : ℕ} (u : IsUnit (q : O)) {a b : O} (ha : a ^ q = 1)
    (hb : b ^ q = 1) (n : b ≠ a) : IsUnit (a - b) := by
  by_contra k
  have e : IsLocalRing.residue O b = IsLocalRing.residue O a := (Ideal.Quotient.eq.2 k).symm
  have := congrArg (IsLocalRing.residue O) ((mul_eq_zero.1 ((Commute.all a b).geom_sum₂_mul q |>.trans (by rw [ha, hb, sub_self]))).resolve_right
    (sub_ne_zero.2 n.symm))
  simp only [map_sum, map_mul, map_pow, e, geom_sum₂_self, map_zero] at this
  rcases q with _ | q
  · simp at u
  · exact (((u.mul ((IsUnit.of_pow_eq_one ha q.succ_ne_zero).pow q)).map (IsLocalRing.residue O)).ne_zero) (by simpa using this)
theorem w583116 {G B : Type} [Group G] [CommRing B] [IsDomain B] [CharZero B] [MulSemiringAction G B] {a : B} (h : IsAlgebraic ℤ a) :
    (MulAction.orbit G a).Finite := by
  obtain ⟨P, n, e⟩ := h
  refine (P.rootSet_finite B).subset ?_
  rintro _ ⟨g, rfl⟩
  exact mem_rootSet.2 ⟨n, (aeval_algHom_apply (MulSemiringAction.toRingHom G B g).toIntAlgHom a P).trans (by rw [e, map_zero])⟩
theorem up {A B : Type} [CommRing A] [CommRing B] {φ : A →+* B} (e : φ.Etale) (f : φ.Finite) (Q : Subring B) (l : ∀ a, φ a ∈ Q) :
    Module.Finite Q B ∧ Algebra.FormallyUnramified Q B := by
  algebraize [φ, φ.codRestrict Q l]
  haveI : IsScalarTower A Q B := .of_algebraMap_eq fun _ => rfl
  exact ⟨.of_restrictScalars_finite A Q B, .of_restrictScalars A Q B⟩
theorem w178477 {R W S ι : Type} [CommRing R] [CommRing W] [CommRing S] [Algebra R S] [Fintype ι] [DecidableEq ι] (w : W →+* S)
    (e : (Int.castRingHom W).Etale) (b : ι → S) (g : ∀ T : Subalgebra R S, (∀ c, w c ∈ T) → (∀ i, b i ∈ T) → T = ⊤)
    (h : ∀ i, ∃ (n : ℕ) (a : Fin n → R) (c : Fin n → W) (G : Fin n → MvPolynomial ι ℤ),
      ∑ k, w (c k) • a k • w636601 b (G k) = Pi.single (some i) 1) : Algebra.FormallyUnramified R S ∧ Algebra.FiniteType R S := by
  classical
  haveI : Algebra.Etale ℤ W := RingHom.etale_algebraMap.1 e
  constructor
  · let D := KaehlerDifferential.D R S
    have w080424 : ∀ c, D (w c) = 0 := fun c => by
      letI := Module.compHom Ω[S⁄R] w
      let D' : Derivation ℤ W Ω[S⁄R] := .mk' (D.toAddMonoidHom.comp w.toAddMonoidHom).toIntLinearMap fun a b =>
        (congrArg D (map_mul w a b)).trans (D.leibniz _ _)
      exact (D'.liftKaehlerDifferential_comp_D c).symm.trans (by rw [Subsingleton.elim (KaehlerDifferential.D _ _ c) 0, map_zero])
    let T : Subalgebra R S :=
      { carrier := {s | D s = 0}
        mul_mem' := fun (u : D _ = 0) (v : D _ = 0) => by simp [u, v]
        add_mem' := fun (u : D _ = 0) (v : D _ = 0) => by simp [u, v]
        algebraMap_mem' := D.map_algebraMap }
    have t := g T w080424 fun i => by
      obtain ⟨n, a, c, G, h⟩ := h i
      have h0 := congrArg D (congrFun h none)
      have h1 : ∑ j, (∑ k, w (c k) • a k • w636601 b (G k)) (some j) • D (b j) = D (b i) := by rw [h]; simp [Pi.single_apply]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, D.leibniz, w080424, smul_zero, add_zero, D.map_smul, w605485,
        Finset.sum_smul, Finset.smul_sum, mul_smul, smul_assoc] at h0 h1
      exact h1.symm.trans (Finset.sum_comm.trans (h0.trans (by simp)))
    refine ⟨subsingleton_of_forall_eq 0 fun x => ?_⟩
    exact ((KaehlerDifferential.span_range_derivation R S).ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun s =>
      (t.ge trivial : s ∈ T))) : ⊤ ≤ ⊥) trivial
  · obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType ℤ W).out
    refine ⟨s.image w ∪ Finset.univ.image b, g _ (fun c => ?_) fun i => Algebra.subset_adjoin (by simp)⟩
    exact Algebra.adjoin_le (S := ((Algebra.adjoin R _).restrictScalars ℤ).comap w.toIntAlgHom)
      (fun x m => Algebra.subset_adjoin (by simpa using .inl ⟨x, m, rfl⟩)) (hs.ge trivial)

theorem v233583 {O P B G X J : Type} [CommRing O] [IsDomain O] [ValuationRing O] [CommRing P] [CommRing B] [IsDomain B] [Group G]
    [MulSemiringAction G B] (κ : O →+* B) (w872477 : Function.Injective κ) (ι : P →+* B) (gc : G → O → O)
    (w320304 : ∀ g c, g • κ c = κ (gc g c)) (gi : ∀ (g : G) a, g • ι a = ι a) (f : X → J → B) (w341874 : ∀ (g : G) x j, g • f x j = f x j)
    (r : J → B) (w779923 : ∀ (g : G) j, g • r j = r j) {Q : Subring B} (l : Q ≤ ι.range ⊔ κ.range) (h : r ∈ Submodule.span Q (Set.range f)) :
    ∃ (n : ℕ) (a : Fin n → P × X) (c : Fin n → O), (∀ j, ∑ k, κ (c k) * (ι (a k).1 * f (a k).2 j) = r j) ∧ ∀ g k, gc g (c k) = c k := by
  letI := κ.toAlgebra
  let T := Submodule.span O (Set.range fun a : P × X => ι a.1 • f a.2)
  let U : Subring B :=
    { carrier := {q | ∀ v ∈ T, q • v ∈ T}
      mul_mem' := fun u w v m => by rw [mul_smul]; exact u _ (w v m)
      one_mem' := fun v m => by rwa [one_smul]
      add_mem' := fun u w v m => by rw [add_smul]; exact add_mem (u v m) (w v m)
      zero_mem' := fun v m => by rw [zero_smul]; exact zero_mem _
      neg_mem' := fun u v m => by rw [neg_smul]; exact neg_mem (u v m) }
  have w076694 : Q ≤ U := l.trans (sup_le (fun _ ⟨q, e⟩ v u => e ▸ (Submodule.span_le (p := T.comap
    ((LinearMap.lsmul B (J → B) (ι q)).restrictScalars O))).2 (Set.range_subset_iff.2 fun a => Submodule.subset_span
      ⟨(q * a.1, a.2), by simp [smul_smul, mul_comm]⟩) u) fun _ ⟨c, e⟩ v u => e ▸ T.smul_mem c u)
  obtain ⟨n, c, m, u⟩ := Submodule.mem_span_set'.1 (Submodule.span_induction (R := Q) (s := Set.range f) (p := fun x _ => x ∈ T)
    (fun _ ⟨x, u⟩ => Submodule.subset_span ⟨(1, x), by simpa using u⟩) (zero_mem _)
    (fun _ _ _ _ u v => add_mem u v) (fun a _ _ u => w076694 a.2 _ u) h)
  choose a ha using fun k => (m k).2
  obtain ⟨c, u, w⟩ := v957874 (fun r x u => (smul_eq_zero (r := κ r)).1 u |>.imp_left (map_eq_zero_iff κ w872477).1) (Set.range gc)
    (Set.forall_mem_range.2 fun g => w872477 (by rw [← w320304, map_zero, smul_zero])) (fun k => ι (a k).1 • f (a k).2) r
    (Set.forall_mem_range.2 fun g c u => funext fun o => by
      rw [← w779923 g, ← u, Finset.sum_apply, Finset.sum_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ => ((smul_mul' g (κ (c k)) (ι (a k).1 * f (a k).2 o)).trans (by
        rw [w320304, smul_mul', gi, w341874]; rfl)).symm) ⟨c, by simpa only [ha] using u⟩
  exact ⟨n, a, c, fun j => by rw [← u, Finset.sum_apply]; rfl, fun g => w _ ⟨g, rfl⟩⟩

set_option maxHeartbeats 600000 in
theorem w566004 (dec : w024916) (w278648 : w877933) : w164138 := by
  intro p V F _ _ P B h n t G E hp w573381 w368920 e f hI hG op
  classical
  obtain ⟨-, d2, d3⟩ := dec p V hp w573381
  haveI : CharZero F := (algebraMap w340002 F).charZero_iff (algebraMap w340002 F).injective |>.1 inferInstance
  let O := V.comap (algebraMap w340002 ℂ)
  have w951349 : ¬ IsUnit (p : O) := fun u => w573381.ne ((V.valuation_eq_one_iff p).1 (by
    simpa using u.map (((algebraMap w340002 ℂ).comp O.subtype).codRestrict V fun c => c.2)))
  let κ : O →+* B := ((algebraMap w340002 F).comp O.subtype).codRestrict B fun c => h (le_sup_right (a := P) ⟨c, c.2, rfl⟩)
  have w872477 : Function.Injective κ := fun a b u => Subtype.ext ((algebraMap w340002 F).injective (congrArg Subtype.val u))
  letI : MulSemiringAction G B := .compHom B ((MonoidHom.snd _ _).comp G.subtype)
  let gc : G → O → O := fun g c => ⟨⟨g.1.1 c, mem_algebraicClosure_iff.2 (w795168 _ (w119897 c))⟩, ((hG g g.2).1 _ (w119897 c)).2 c.2⟩
  have w320304 : ∀ (g : G) c, g • κ c = κ (gc g c) := fun g c => Subtype.ext (((hG g g.2).2 _).2.2 c (gc g c) rfl rfl)
  have w341874 : ∀ (g : G) c, g • κ c = κ c → g.1.1 c = c := fun g c u => congrArg (·.1.1) (w872477 ((w320304 g c).symm.trans u))
  have w488808 : ∀ c, IsAlgebraic ℤ (κ c) := fun c => ((isAlgebraic_algHom_iff O.subtype.toIntAlgHom Subtype.val_injective).1
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ w340002).2 (Algebra.IsAlgebraic.isAlgebraic c.1))).algHom κ.toIntAlgHom
  have pr : ∀ b, ∃ a, ∀ g : G, g • κ a = κ a → g • b = b := fun b => by
    obtain ⟨A, u⟩ := op b
    obtain ⟨a, m, -, k⟩ := w288477 V A
    exact ⟨⟨a, m⟩, fun g w => u g g.2 (k _ (w341874 g _ w))⟩
  let Q := P.comap B.subtype ⊔ κ.range
  have w082622 : ∀ a, Subring.inclusion h a ∈ Q := fun a => by
    obtain ⟨b, u, w⟩ := (sup_le (fun x m => ⟨⟨x, h (le_sup_left (a := P) m)⟩, le_sup_left (b := κ.range) m, rfl⟩) fun _ ⟨c, m, u⟩ =>
      ⟨κ ⟨c, m⟩, le_sup_right (b := κ.range) ⟨_, rfl⟩, u⟩ : P ⊔ w220534 F V.toSubring ≤ Q.map B.subtype) a.2
    exact (Subtype.ext w : b = Subring.inclusion h a) ▸ u
  let B₀ := FixedPoints.subring B G
  let C := Algebra.adjoin Q (B₀ : Set B)
  have fx : ∀ b, (∀ g : G, g • b = b) → b ∈ C.toSubring := fun b u => Algebra.subset_adjoin u
  have w730600 : ∀ c, κ c ∈ C.toSubring := fun c => C.algebraMap_mem ⟨_, le_sup_right (b := κ.range) ⟨c, rfl⟩⟩
  let I : Subgroup G :=
    { carrier := {g | w231743 V g.1.1}
      mul_mem' := fun {a b} u w x m i => by
        have := V.valuation.map_add_lt (u _ (((d2 _ w).1 x i).2 m) (w795168 _ i)) (w x m i)
        rwa [sub_add_sub_cancel] at this
      one_mem' := fun x _ _ => by simp
      inv_mem' := fun u => (d2 _ u).2 }
  have w254510 : ∀ b, (∀ g : I, g • b = b) → b ∈ C.toSubring := fun b u => by
    obtain ⟨A, hA⟩ := op b
    obtain ⟨q, w729349, hq⟩ := (d3 (A.image Subtype.val) (Finset.forall_mem_image.2 fun c _ => w119897 c)).2
    have q0 : q ≠ 0 := fun e => hp.ne_one (by simpa [e] using w729349)
    have hω := Complex.isPrimitiveRoot_exp q q0
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((hω.isIntegral (Nat.pos_of_ne_zero q0)).tower_top (A := V))
    let ω : O := ⟨⟨_, mem_algebraicClosure_iff'.2 (hω.isIntegral (Nat.pos_of_ne_zero q0)).tower_top⟩, (congrArg (· ∈ V) hw).mp w.2⟩
    have w641236 : ω ^ q = 1 := Subtype.ext (Subtype.ext hω.pow_eq_one)
    obtain ⟨_, ⟨c, ⟨c, rfl⟩, rfl⟩, m⟩ := w891608 fx (w730600 ω) (w583116 (w488808 ω)) (b := b) (fun g k => by
      haveI : NeZero q := ⟨q0⟩
      obtain ⟨τ, i, hτ⟩ := hq _ (hG g g.2).1 fun x m => by
        obtain ⟨j, -, rfl⟩ := hω.eq_pow_of_pow_eq_one m
        exact (map_pow _ _ _).trans (congrArg (· ^ j) (w341874 g ω k))
      obtain ⟨Ψ, m⟩ := hI τ i
      have := hA _ ((⟨_, m⟩ : G)⁻¹ * g).2 fun c k => τ.symm_apply_eq.2 (hτ c (Finset.mem_image_of_mem _ k)).symm
      exact (Ψ.symm_apply_eq.1 this).trans (u ⟨⟨_, m⟩, i⟩)) ((IsUnit.submonoid O).map κ) fun g k =>
        ⟨_, w074967 (w702239 w951349 w729349) w641236 (w872477 (by rw [map_pow, ← w320304, ← smul_pow', ← map_pow, w641236, map_one, smul_one]))
          fun e => k (by rw [w320304, e]), by rw [w320304, map_sub]⟩
    simpa [← mul_assoc, ← map_mul] using mul_mem (w730600 c⁻¹.1) m
  have top : C.toSubring = ⊤ := by
    obtain ⟨_, _⟩ := up e f C.toSubring fun a => C.algebraMap_mem ⟨_, w082622 a⟩
    refine w069986 _ fun k _ _ x y u => RingHom.ext fun b => ?_
    obtain ⟨a, ha⟩ := pr b
    by_cases p0 : (p : k) = 0
    · haveI : Fintype (MulAction.orbit I b) := (((w679632 (w583116 (w488808 a)) ha).image Prod.snd).subset (by
        rintro _ ⟨g, rfl⟩; exact ⟨_, ⟨g.1, rfl⟩, rfl⟩)).fintype
      have : (∏ w : MulAction.orbit I b, (X - Polynomial.C w.1)).map x = (∏ w : MulAction.orbit I b, (X - Polynomial.C w.1)).map y :=
        Polynomial.ext fun j => by
        rw [coeff_map, coeff_map, u _ (w169297 w254510 (fun w : MulAction.orbit I b => X - Polynomial.C w.1) (fun g w => by rw [smul_sub, smul_X, smul_C]; rfl) j).2]
      have := congrArg (eval (y b)) this
      simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, eval_prod, eval_sub, eval_X, eval_C] at this
      obtain ⟨⟨_, g, rfl⟩, -, w⟩ := Finset.prod_eq_zero_iff.1 (this.trans (Finset.prod_eq_zero
        (Finset.mem_univ ⟨b, MulAction.mem_orbit_self b⟩) (sub_self _)))
      have := (RingHom.ker_isPrime x).radical_le_iff.2 ((Ideal.span_singleton_le_iff_mem _).2 (by simpa using p0))
        (((hG _ g.1.2).2 b).2.1 g.2)
      exact ((RingHom.sub_mem_ker_iff x).1 this).symm.trans (sub_eq_zero.1 w).symm
    · obtain ⟨_, ⟨c, c0, rfl⟩, m⟩ := w891608 fx (w730600 a) (w583116 (w488808 a)) ha ((nonZeroDivisors O).map κ) fun g k =>
        ⟨_, mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.2 fun e : a = gc g a => k (by rw [w320304, ← e])), by rw [w320304, map_sub]⟩
      obtain ⟨j, w⟩ := w597381 O hp w951349 (nonZeroDivisors.ne_zero c0)
      refine mul_left_cancel₀ (ne_zero_of_dvd_ne_zero ?_ (map_dvd (x.comp κ) w)) ?_
      · simpa using fun e => (p0 e).elim
      · simpa only [RingHom.comp_apply, map_mul, ← u _ (w730600 c)] using u _ m
  obtain ⟨w379032, un⟩ := up e f Q w082622
  have sp : Submodule.span Q (B₀ : Set B) = ⊤ := by
    have := Algebra.adjoin_eq_span Q (B₀ : Set B)
    rw [show Submonoid.closure (B₀ : Set B) = B₀.toSubmonoid from Submonoid.closure_eq _] at this
    exact this.symm.trans (top_unique fun b _ => top.ge trivial)
  obtain ⟨s, s0, hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (sp.symm ▸ w379032.fg_top)
  let b : ↥(s ∪ E) → B := Subtype.val
  have w277002 : ∀ i, b i ∈ B₀ := fun i => (Finset.mem_union.1 i.2).elim (@s0 _) fun m g => ((hG _ g.2).2 _).1 (.inr m)
  have gen : ∀ T : Subring B, Q ≤ T → (∀ i, b i ∈ T) → T = ⊤ := fun T l m => top_unique fun x _ => by
    have : x ∈ Submodule.span Q (s : Set B) := (hs.symm.trans sp).ge trivial
    induction this using Submodule.span_induction with
    | mem x u => exact m ⟨x, Finset.mem_union_left _ u⟩
    | zero => exact zero_mem _
    | add _ _ _ _ u v => exact add_mem (u trivial) (v trivial)
    | smul a _ _ u => exact mul_mem (l a.2) (u trivial)
  let ι : P →+* B := Subring.inclusion (le_sup_left.trans h)
  have key := fun i => v233583 κ w872477 ι gc w320304 (fun g a => ((hG _ g.2).2 _).1 (.inl a.2)) (w636601 b)
    (fun g x o => MvPolynomial.eval₂_mem (s := B₀) (fun _ _ => intCast_mem B₀ _) w277002 g) (Pi.single (some i) 1)
    (fun g o => by simp only [Pi.single_apply, smul_ite, smul_one, smul_zero]) (sup_le_sup_right (fun x m => ⟨⟨x, m⟩, rfl⟩) _)
    (w413448 b Q (gen _ le_sup_left fun i => v836320 (Subring.subset_closure ⟨i, rfl⟩)) i)
  choose m a c w456038 w475049 using key
  let E' := Finset.univ.image fun x : Σ i, Fin (m i) => (c x.1 x.2).1.1
  obtain ⟨W, w247127, w187560, w850106⟩ := (d3 E' (Finset.forall_mem_image.2 fun x _ => w119897 _)).1 (Finset.forall_mem_image.2 fun x _ =>
    ⟨(c _ _).2, fun σ i => let ⟨_, u⟩ := hI σ i; congrArg (·.1.1) (w475049 _ ⟨_, u⟩ _)⟩)
  have cl : ∀ L : Subfield ℂ, (∀ i k, (c i k).1.1 ∈ L) → ∀ x : W, x.1 ∈ L := fun L u x =>
    Subfield.closure_le.2 (Finset.forall_mem_image.2 fun y _ => u y.1 y.2 : ∀ z ∈ E', z ∈ L) (w187560 x.2).2
  let w : W →+* O := (W.subtype.codRestrict w340002 (cl w340002.toSubfield fun i k => (c i k).1.2)).codRestrict O fun x => (w187560 x.2).1
  let S := (ι.range ⊔ (κ.comp w).range ⊔ Subring.closure (Set.range b)).map B.subtype
  have l : P ≤ S := fun x u => ⟨ι ⟨x, u⟩, v212333 (v212333 ⟨_, rfl⟩), rfl⟩
  have lb : ∀ i, (b i).1 ∈ S := fun i => ⟨_, v836320 (Subring.subset_closure ⟨i, rfl⟩), rfl⟩
  have le : ∀ T : Subring B, (∀ x, ι x ∈ T) → (∀ x, κ (w x) ∈ T) → (∀ i, b i ∈ T) → ∀ x : B, x.1 ∈ S → x ∈ T := fun T u v r x ⟨y, m, e⟩ =>
    (Subtype.ext e : y = x) ▸ sup_le (sup_le (fun _ ⟨x, e⟩ => e ▸ u x) fun _ ⟨x, e⟩ => e ▸ v x)
      (Subring.closure_le.2 (Set.range_subset_iff.2 r)) m
  have w676976 : S ≤ B := fun _ ⟨y, _, e⟩ => e ▸ y.2
  refine ⟨S, l, ?_, le_antisymm (sup_le w676976 (le_sup_right.trans h)) fun x u => (gen ((S ⊔ w220534 F V.toSubring).comap B.subtype)
    (sup_le (fun y m => le_sup_left (a := S) (l m)) fun _ ⟨y, e⟩ => e ▸ le_sup_right (a := S) ⟨y, y.2, rfl⟩)
    fun i => le_sup_left (a := S) (lb i)).ge (Subring.mem_top ⟨x, u⟩), fun x => ⟨fun u => lb ⟨x, Finset.mem_union_right _ u⟩, fun u g v =>
      le B₀ (fun y g => ((hG _ g.2).2 _).1 (.inl y.2)) (fun y g => (w320304 g _).trans (congrArg κ (Subtype.ext (Subtype.ext
        (cl (g.1.1.toRingHom.eqLocusField (.id ℂ)) (fun i k => (congrArg (fun x : O => x.1.1) (w475049 i g k) :)) y))))) w277002 x u ⟨g, v⟩⟩⟩
  letI := (Subring.inclusion l).toAlgebra
  obtain ⟨w408590, -, -, -, nm⟩ := w278648 n P t w368920
  haveI := (nm inferInstance).1
  haveI : FaithfulSMul P S := (faithfulSMul_iff_algebraMap_injective _ _).2 (Subring.inclusion_injective l)
  obtain ⟨_, w785716⟩ := w178477 (R := P) ((B.subtype.comp (κ.comp w)).codRestrict S fun x =>
    ⟨_, v212333 (v836320 ⟨x, rfl⟩), rfl⟩) w247127 (fun i => ⟨_, lb i⟩) (fun T u v => top_unique fun x _ => by
      obtain ⟨y, r, e⟩ := le (T.toSubring.map (Subring.inclusion w676976)) (fun y => ⟨_, T.algebraMap_mem y, rfl⟩) (fun y => ⟨_, u y, rfl⟩)
        (fun i => ⟨_, v i, rfl⟩) ⟨x, w676976 x.2⟩ x.2
      exact (Subtype.ext (congrArg Subtype.val e :) : y = x) ▸ r) fun i =>
    ⟨_, fun k => (a i k).1, fun k => ⟨_, w850106 _ (Finset.mem_image_of_mem _ (Finset.mem_univ ⟨i, k⟩))⟩, fun k => (a i k).2,
      funext fun o => Subring.inclusion_injective w676976 (by
        have := w456038 i o
        simp only [Finset.sum_apply, map_sum, Pi.single_apply, apply_ite (Subring.inclusion w676976), map_one, map_zero] at this ⊢
        refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) this
        exact congrArg (fun z => κ (c i k) * (ι (a i k).1 * z)) (MvPolynomial.comp_aeval_apply _ (Subring.inclusion w676976).toIntAlgHom _))⟩
  haveI := Algebra.FinitePresentation.of_finiteType.1 w785716
  exact RingHom.etale_algebraMap.2 w934757.w839382

end w581521.w167885

import P.M64944
import P.M42851
set_option autoImplicit false
noncomputable section
namespace w581521.w476069
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R]
open v011509 (v174850 w189449 w112899 w682062)
open IsLocalRing Polynomial
variable {Λ : v574918 l} {p : ℕ}

theorem w758679 {K F : Type} [Field K] [Field F] {W : ValuationSubring K} {σ : W →+* W} (w : w777908 p σ) (f : K →+* F) (h : n + 1 < p)
    {M : w427199 n K} {z : F} {v} (v0 : v ≠ 0) (w573381 : f.mapMatrix M *ᵥ v = z • v) (r : ℕ) (e : z ^ p ^ r = 1) : z = 1 := by
  have := Fact.mk w.hp
  have w857491 : ∀ i : ℕ, f.mapMatrix (M ^ i) *ᵥ v = z ^ i • v := fun i => i.rec (by simp) fun i ih => by
    rw [pow_succ', map_mul, ← mulVec_mulVec, ih, mulVec_smul, w573381, smul_smul, pow_succ]
  induction r with
  | zero => simpa using e
  | succ r ih =>
    refine ih (by_contra fun t => ?_)
    rw [pow_succ, pow_mul] at e
    replace w857491 := w857491 (p ^ r)
    generalize z ^ p ^ r = z, M ^ p ^ r = M at w857491 e t
    let _ := f.toAlgebra
    have E := cyclotomic_comp_X_add_one_isEisensteinAt p
    have m : ((cyclotomic p ℤ).comp (X + 1)).Monic := (cyclotomic.monic p ℤ).comp_X_add_C 1
    have d : ((cyclotomic p ℤ).comp (X + 1)).natDegree = p - 1 := by
      rw [natDegree_comp, natDegree_cyclotomic, Nat.totient_prime w.hp, ← C_1, natDegree_X_add_C, mul_one]
    have c0 : ((cyclotomic p ℤ).comp (X + 1)).coeff 0 = p := by simp [coeff_zero_eq_eval_zero, eval_comp]
    have z0 : aeval (z - 1) ((cyclotomic p ℤ).comp (X + 1)) = 0 := by
      have := (geom_sum_mul z p).trans (sub_eq_zero.2 e)
      simpa [aeval_comp, cyclotomic_prime, sub_eq_zero, t] using this
    generalize (cyclotomic p ℤ).comp (X + 1) = P at E m d c0 z0
    have m' := m.map (Int.castRingHom W)
    have i := m'.irreducible_iff_irreducible_map_fraction_map (K := K) |>.1 ((m'.isEisensteinAt_of_mem_of_notMem (maximalIdeal.isMaximal W).ne_top
      (fun {a} b => by
        rw [coeff_map, w.max, Ideal.mem_span_singleton]
        simpa using map_dvd (Int.castRingHom W) (Ideal.mem_span_singleton.1 (E.mem (m.natDegree_map (Int.castRingHom W) ▸ b)))) (by
        rw [coeff_map, c0, map_natCast, w.max, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        rintro ⟨b, hb⟩
        exact one_ne_zero ((map_one (residue W)).symm.trans (w.v163401.2 ⟨b, w.reg.left (by simpa [pow_two, mul_assoc] using hb)⟩)))).irreducible
      inferInstance m'.isPrimitive (by rw [m.natDegree_map]; omega))
    rw [Polynomial.map_map, RingHom.ext_int (RingHom.comp _ _) (algebraMap ℤ K)] at i
    have := natDegree_le_of_dvd (minpoly.dvd K (z - 1) (p := (M - 1).charpoly) (by
      rw [aeval_def, ← eval_map, ← charpoly_map, eval_charpoly]
      refine exists_mulVec_eq_zero_iff.1 ⟨v, v0, ?_⟩
      rw [show (M - 1).map (algebraMap K F) = f.mapMatrix (M - 1) from rfl, map_sub f.mapMatrix, map_one, sub_mulVec, sub_mulVec, w857491, one_mulVec]
      ext; simp [mulVec_diagonal, sub_mul])) (charpoly_monic _).ne_zero
    rw [← minpoly.eq_of_irreducible_of_monic i (by rwa [aeval_map_algebraMap]) (m.map _), m.natDegree_map, charpoly_natDegree_eq_dim, Fintype.card_fin] at this
    omega
theorem w543964 {F : Type} [Field F] (V : ValuationSubring F) (hp : p.Prime) (w165243 : (p : F) ∈ V.nonunits) {M : w427199 n F} (h : ∀ a b, ((M - 1) ^ n) a b ∈ V.nonunits)
    {z : F} {v} (v0 : v ≠ 0) (w573381 : M *ᵥ v = z • v) {m : ℕ} (m0 : m ≠ 0) (e : z ^ m = 1) : ∃ r, z ^ p ^ r = 1 := by
  obtain ⟨z, rfl⟩ : ∃ y : V, y = z := ⟨⟨z, V.mem_of_valuation_le_one z ((pow_eq_one_iff_of_nonneg zero_le' m0).1
    ((map_pow V.valuation z m).symm.trans (by rw [e, map_one]))).le⟩, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : w427199 n V, V.subtype.mapMatrix A = (M - 1) ^ n := ⟨of fun a b => ⟨_, V.nonunits_subset (h a b)⟩, rfl⟩
  have w857491 : ∀ i : ℕ, (M - 1) ^ i *ᵥ v = (z.1 - 1) ^ i • v := fun i => i.rec (by simp) fun i ih => by
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, sub_mulVec, w573381, one_mulVec, pow_succ, mul_smul, sub_smul, one_smul]
  have d := congrArg (residue V) (V.subtype_injective (a₁ := (diagonal (fun _ => (z - 1) ^ n) - A).det) (a₂ := 0) (by
    rw [RingHom.map_det, map_zero, map_sub, hA]
    exact exists_mulVec_eq_zero_iff.1 ⟨v, v0, by rw [sub_mulVec, w857491]; ext; simp [mulVec_diagonal]⟩))
  rw [RingHom.map_det, map_sub, show (residue V).mapMatrix A = 0 from Matrix.ext fun a b => (residue_eq_zero_iff _).2
    (V.coe_mem_nonunits_iff.1 (Set.mem_of_eq_of_mem (congrFun₂ hA a b) (h a b)))] at d
  have w617143 : residue V z = 1 := sub_eq_zero.1 (by_contra fun t => by simp [t] at d)
  obtain ⟨r, b, w747348, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m0 p hp.ne_one
  obtain ⟨s, t, f⟩ := Nat.Coprime.cast (R := ResidueField V) (hp.coprime_iff_not_dvd.2 w747348)
  rw [← map_natCast (residue V) p, (residue_eq_zero_iff _).2 (V.coe_mem_nonunits_iff.1 w165243), mul_zero, zero_add] at f
  refine ⟨r, congrArg Subtype.val (sub_eq_zero.1 ((mul_eq_zero.1 ((geom_sum_mul (z ^ p ^ r) b).trans
    (sub_eq_zero.2 ((pow_mul z _ b).symm.trans (Subtype.ext e))))).resolve_left fun o => right_ne_zero_of_mul_eq_one f ?_))⟩
  simpa [w617143] using congrArg (residue V) o
variable {k : Type} [Field k] (γ : w753623 H k) (δ : w112899 H k) (μ : w141995 H k) {g g' t t' u : w427199 n k}
include γ δ μ
theorem w753623.w553621 (hm : w954675 H.L g) (e : g * g' = 1) (p : g' ∈ w646443 H k Λ) (p' : g' ∈ w646443 H k (Λ : Set _)ᶜ) : ∃ r, 0 < r ∧ g ^ r ∈ G H Λ ⊤ := by
  have w070244 : ∀ r : ℕ, g ^ r * g' ^ r = 1 := fun r => by rw [← Commute.mul_pow (e.trans (mul_eq_one_comm.1 e).symm), e, one_pow]
  choose w a a' s h using fun r : ℕ => γ.w499190 δ μ (.id k) (fun _ s s' h => ⟨s, s', h⟩) ((w624951 H k ⊤).pow_mem (x := g) ⟨hm, fun _ _ z => (z trivial).elim⟩ r).1
    (w070244 r) (pow_mem p r) (pow_mem p' r)
  obtain ⟨i, j, lt, f⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun r b => w r (H.wt b)) (t := {f | ∀ b, f b ∈ Set.range H.wt})
    (fun r b => w467540 (s r).mon (s r).inv b) (Set.Finite.pi' fun _ => Set.finite_range _)
  obtain ⟨y, w223984, -, y2⟩ := γ.w086024 (h i)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt lt
  have := mul_mem w223984 (h (i + r + 1))
  rw [← (w897359.v584265 δ (w467540 (s i).mon (s i).inv) (s i) (show w897359 H (w i) (a (i + r + 1)) (a' (i + r + 1)) by
    rw [γ.w739279.w973791 (congrFun f)]; exact s _)).2, add_assoc, pow_add, ← mul_assoc _ (g ^ i), ← mul_assoc, y2,
    one_mul] at this
  exact ⟨_, r.succ_pos, this⟩
theorem w753623.w643162 (ht : t ∈ T H ⊤) (r : ∀ i, H.wt i ≠ 0 → t i i ≠ 1) (ht' : t' ∈ T H ⊤) (hu : u ∈ w938593 H ⊤ ⊤ 1) (c : t' * u = u * t')
    (hg : g ∈ G H ⊤ ⊤) (e : g * t = t' * u * g) : ∃ w, v174850 H w g := by
  have w374330 : ∀ {s s' a : w427199 n k}, s ∈ T H ⊤ → s' ∈ T H ⊤ → (∀ i, H.wt i ≠ 0 → s' i i ≠ 1) → a * s = s' * a → a ∈ w646443 H k {0} := fun {s s' a} p q r e =>
    w992252.2 fun i j f o => by
      obtain ⟨y, -, rfl⟩ := v011509.w468405.1 p
      obtain ⟨d, rfl⟩ := w358790 q
      have := congrFun₂ e i j
      rw [v011509.w150603, mul_diagonal, diagonal_mul, show H.wt j = 0 from o, v011509.w378349, Units.val_one, mul_one] at this
      exact by_contra fun z => r i f ((diagonal_apply_eq d i).trans ((mul_eq_right₀ z).1 this.symm))
  have r' : ∀ i, H.wt i ≠ 0 → t' i i ≠ 1 := by
    obtain ⟨a, a1, s, s1, v, v1, rfl⟩ := γ.w530282 (v011509.w546576 γ.w739279) (v011509.w546576 γ.w739279) hg
    obtain ⟨y, w223984, y2⟩ := v011509.w793776 ht' (mul_mem hu a1)
    obtain ⟨a', a2, -, a3⟩ := γ.w340419 a1
    obtain ⟨v', v2, v3, -⟩ := γ.w340419 v1
    obtain ⟨q, w087246, w105579, w358612⟩ := w296321 ht
    obtain ⟨z, w617143, w020316⟩ := v011509.w793776 w087246 v1
    obtain ⟨b, w, w747348, -⟩ := mul_mem (w953656 ht') s1
    obtain ⟨b', w', w583709, -⟩ := mul_mem s1 (w953656 ht)
    have f := δ.w118672 (γ.w484050 b).1 (by simpa only [map_zero] using w747348.w133764 0) b' w583709 (mul_mem a2 w223984) (mul_mem w617143 v2) (by
      rw [mul_assoc a', ← mul_assoc y, ← y2, ← mul_one (t' * (u * a) * s), ← v3, ← mul_assoc _ v, ← mul_assoc t', mul_assoc (t' * u), mul_assoc (t' * u), ← e,
        ← mul_one z, ← w358612, ← mul_assoc z, ← w020316]
      simp only [mul_assoc, ← mul_assoc a', ← mul_assoc t q, a3, w105579, one_mul])
    obtain ⟨s2, w, w624511, -⟩ := s1
    obtain ⟨d, rfl⟩ := w358790 ht
    obtain ⟨d', rfl⟩ := w358790 ht'
    intro i hi
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Matrix.mul_apply.symm.trans (congrFun₂ (γ.w086024 s2).choose_spec.2.1 i i)).trans_ne (by simp))
    have := congrFun₂ f i j
    rw [mul_diagonal, diagonal_mul, mul_comm] at this
    rw [diagonal_apply_eq, mul_left_cancel₀ (left_ne_zero_of_mul hj) this, ← diagonal_apply_eq d]
    exact r j fun o => left_ne_zero_of_mul hj (w624511 i j (by rwa [o, map_zero]))
  obtain ⟨h, d, hd, h0, -, d2⟩ := γ.v675756
  have q := (γ.w171840.1 hu).1 h
  rw [show u *ᵥ h = h from funext fun a => (em (H.wt a = 0)).elim (γ.w819132 hu h0) fun f => by rw [w374330 ht' ht' r' c.symm h h0 a f, h0 a f], hd] at q
  obtain rfl := γ.v220620 hu fun a b f => (d2 a b fun z => f (by rw [z, sub_self]; exact zero_mem (w915899 _))).mul_right_eq_zero.1 (by
    have := congrFun₂ q a b
    rw [mul_diagonal, diagonal_mul] at this
    linear_combination -this)
  obtain ⟨g', -, g1, g2⟩ := γ.w086024 hg
  rw [mul_one] at e
  exact γ.v454453 μ (γ.w484050 hg).1 g1 (w374330 ht ht' r' e) (w374330 ht' ht r (by
    rw [← mul_one (g' * t'), ← g1, ← mul_assoc, mul_assoc g', ← e, ← mul_assoc, g2, one_mul]))
omit γ δ μ
theorem w408590 (w644784 : w380013.w460388) (reg : w672629) : w438664.v512523 := fun s => by
  obtain ⟨c, c0, hc⟩ := s.hH.1.w153357
  obtain ⟨c', -, hr⟩ := w735034 reg s.hH.1
  refine ⟨c + s.s.N + 1, by omega, ?_⟩
  rintro p e rfl hp Λ _ j ϱ m m0 ⟨k, w456038, rfl⟩ ⟨t1, -, w823203⟩ ⟨-, w583709⟩ ⟨w630743, w367541⟩ w030712 w437510 w908106
  have w := w433164 w644784 e
  obtain ⟨w183223, w986260, -⟩ := hc e.W (w.v791575 (w.hp.coprime_factorial_of_lt (by omega)))
  obtain ⟨γ, δ, μ, -⟩ := hc ℂ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
  obtain ⟨w457498, r1, r2, w080042⟩ := γ.w086024 t1
  obtain rfl := inv_eq_right_inv r2
  have w391106 : ∀ g, ϱ * (ϱ⁻¹ * g * ϱ) = g * ϱ := fun g => by rw [← mul_assoc, ← mul_assoc, r2, one_mul]
  have w729944 : e.C j ∈ G e.H ⊤ ⊤ := by
    rw [← mul_one (e.C j), ← r2, ← mul_assoc, ← w391106]; exact mul_mem (mul_mem t1 (w202949 w367541)) r1
  have nu : ∀ {a : ℂ}, e.v.ν a < 1 → a ∈ e.w.V.nonunits := fun {a} h => e.w.V.mem_nonunits_iff_or.2 ((eq_or_ne a 0).imp_right fun z f =>
    ((e.w285451 _).1 f).not_gt (by rw [map_inv₀]; exact (one_lt_inv₀ (e.v.ν.pos z)).2 h))
  obtain ⟨J', w585370, w153466, w710860⟩ := γ.w086024 (pow_mem w729944 m)
  have p1 : J' ∈ w646443 e.H ℂ Λ := fun y a i f => by_contra fun z => f (w908106 _ (by
    rw [mulVec_mulVec, w153466, one_mulVec]; exact fun i z => by_contra fun f => z (a i f)) i z)
  have p2 : e.C j ^ m ∈ w646443 e.H ℂ Λ := fun y a => by
    obtain ⟨⟨v, v1⟩, v2⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (J'.mulVecLin.restrict p1) from fun a b f =>
      Subtype.ext (mulVec_injective_of_isUnit (γ.w667625 w585370).1 (congrArg Subtype.val f))) ⟨y, a⟩
    rwa [← show J' *ᵥ v = y from congrArg Subtype.val v2, mulVec_mulVec, w153466, one_mulVec]
  obtain ⟨r, w575353, hG⟩ := γ.w553621 δ μ (γ.w484050 (pow_mem w729944 m)).1 w153466 p1 (γ.w065835 (γ.w484050 w585370).1 w710860 (by simp) p2)
  rw [← pow_mul] at hG
  let Ω := algebraicClosure ↥(e.K ⊓ RingHom.eqLocusField e.v.σ.toRingHom (RingHom.id ℂ)) ℂ
  have : IsAlgClosed Ω := (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed
  obtain ⟨w889344, w320359, w510753⟩ := hr c' le_rfl Ω (Nat.cast_ne_zero.2 c'.factorial_ne_zero).isUnit
  obtain ⟨f, f1⟩ : ∃ f : w427199 _ Ω, (algebraMap Ω ℂ).mapMatrix f = e.C j := ⟨of fun a b => ⟨_, Ω.algebraMap_mem ⟨(j a b).1, (j a b).2,
    (e.hK.1 _).symm.trans (congrArg Subtype.val (congrFun₂ w630743 a b))⟩⟩, rfl⟩
  obtain ⟨h, h1, t, h2, u, h3, h4, h5⟩ := w889344.w089991 w320359 (w510753 Λ) (w413174.w541907 ⟨w889344, w320359⟩ (algebraMap Ω ℂ) (g := f ^ (m * r))
    (show (algebraMap Ω ℂ).mapMatrix _ ∈ _ by rwa [map_pow, f1]))
  obtain ⟨h', w911673, h7, -⟩ := w889344.w086024 h1
  have a1 := w558780 (algebraMap Ω ℂ) w889344.two h1
  have a2 := w558780 (algebraMap Ω ℂ) w889344.two w911673
  have a3 := congrArg (algebraMap Ω ℂ).mapMatrix h7
  have w560602 : ∀ a b, IsAlgebraic _ ((algebraMap Ω ℂ).mapMatrix h' a b) := fun a b => mem_algebraicClosure_iff.1 (h' a b).2
  have x1 := mul_mem (w359530 le_top a1) t1
  obtain ⟨ω, w838305⟩ := γ.w643162 δ μ (pow_mem w367541 (m * r)) (fun i hi z => w030712 i hi (by
      obtain ⟨d, hd⟩ := w358790 w367541
      obtain ⟨a, ha⟩ := v011509.w463425 r2 i
      have v0 : ϱ *ᵥ Pi.single i 1 ≠ 0 := fun o => ha (by simpa using congrFun o a)
      have w573381 : e.K.subtype.mapMatrix j *ᵥ ϱ *ᵥ Pi.single i 1 = d i • ϱ *ᵥ Pi.single i 1 := by
        rw [mulVec_mulVec, ← mulVec_smul, ← v011509.w665387, mulVec_mulVec, ← hd, w391106]; rfl
      rw [hd, diagonal_pow, diagonal_apply_eq] at z
      obtain ⟨q, hq⟩ := w543964 e.w.V w.hp (nu (e.v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast w.hp.one_lt)))) (fun a b => by
        rw [← map_one e.K.subtype.mapMatrix, ← map_sub, ← map_pow]; exact nu (w437510 a b)) v0 w573381 (Nat.mul_pos m0 w575353).ne' z
      rw [hd, diagonal_apply_eq, w758679 w e.K.subtype (by omega) v0 w573381 q hq])) (w517156 (algebraMap Ω ℂ) h2) (v011509.w378753 (P := (· ∈ w938593 e.H ⊤ ⊤ 1)) (one_mem _) (fun _ _ a _ _ => v011509.w747137 trivial a.2 trivial)
      (fun _ _ => mul_mem) (w785547 (algebraMap Ω ℂ) w889344.two h3))
    (by rw [← map_mul, h5, map_mul]) x1 (by
      rw [mul_assoc, (SemiconjBy.pow_right (w391106 _) _).eq, ← f1, ← map_pow, ← mul_assoc, ← map_mul, h4, map_mul, map_mul, mul_assoc])
  rw [map_mul, map_one] at a3
  generalize (algebraMap Ω ℂ).mapMatrix h = h, (algebraMap Ω ℂ).mapMatrix h' = h' at a1 a2 a3 w560602 x1 w838305
  have w862646 := v011509.w962140 a3 r2
  have it : ∀ g, ϱ⁻¹ * g * ϱ ∈ T e.H ⊤ → h * g * h' ∈ T e.H ⊤ := fun g a => by
    have := w847576 (Λ := ⊥) (Λ' := ⊥) δ (γ.w484050 x1).1 w862646 w838305 (w467540 w838305 w862646) (by simp) (w202949 a)
    rw [mul_assoc h, w391106, mul_assoc h, mul_assoc g, ← mul_assoc ϱ, r2, one_mul, ← mul_assoc] at this
    exact sup_le le_rfl (w185369 fun i p q => (p q).elim) this
  refine ⟨⟨k, v011509.w112899.int (O := e.W) w986260 ?_ (w740360 (A := e.W.toSubring) w986260.two w456038), rfl⟩, h', ⟨a2, w560602, fun τ o => ?_⟩,
    fun g a => ⟨a.1, (inv_eq_left_inv a3).symm ▸ it _ a.2⟩⟩
  · rw [← mul_one k, ← v011509.w082909 (H := e.H) e.μ e.ϖ, ← mul_assoc]
    refine mul_mem (w413174.w541907 ⟨w183223.map e.W.subtype, w986260.map e.W.subtype⟩ e.K.subtype ?_) (w202949 (v011509.w821735 _ _))
    have := mul_mem (mul_mem a2 (w202949 (it _ w583709))) a1
    rwa [mul_assoc, mul_assoc, mul_eq_one_comm.1 a3, mul_one, ← mul_assoc, mul_eq_one_comm.1 a3, one_mul] at this
  obtain ⟨-, v, v1, -⟩ := δ.w049119 (w823203 τ o)
  have w223984 := mul_mem a1 (w558780 τ.toRingHom γ.two a2)
  have y2 := (w838305.mul v1).mul (w026570 τ.toRingHom (w838305.v308409 w862646))
  rw [mul_assoc h, ← mul_assoc ϱ, r2, one_mul, mul_assoc, show ϱ.map τ = τ.toRingHom.mapMatrix ϱ from rfl, ← map_mul, ← mul_assoc ϱ, r2, one_mul] at y2
  rw [inv_eq_left_inv a3]
  exact ⟨w223984, fun a b => let ⟨i, q, _⟩ := y2.ex γ.tow161820 w223984 a; ⟨i, y2.v345744 b q⟩⟩

end w581521.w476069

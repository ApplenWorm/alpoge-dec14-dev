import P.M28940

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.w397618.w858269
open Set Function w581521.w934757 MvPolynomial w534253 Matrix
open Filter hiding map map_map map_id map_injective
open Algebra (adjoin subset_adjoin adjoin_le)
variable {T : w534253} (m : T.w558391) {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ}

scoped instance : IsAlgClosed w340002 := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
def w634662 (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ) : Subring w340002 :=
  (V.toSubring ⊓ K.toSubalgebra.toSubring).comap (algebraMap w340002 ℂ)
theorem w884758 (s : Set T.R) (f : T.R) : f ∈ Subring.closure ((T.w220534 V K : Set T.R) ∪ s) ↔ f ∈ adjoin (w634662 V K) s := by
  rw [Algebra.mem_adjoin_iff, show (T.w220534 V K : Set T.R) = range (algebraMap (w634662 V K) T.R) from
    Set.ext fun _ => ⟨fun ⟨a, u, e⟩ => ⟨⟨a, u⟩, e⟩, fun ⟨a, e⟩ => ⟨a.1, a.2, e⟩⟩]
theorem w755041 {P : Subring w340002 → Prop} (h : ∀ᶠ O in v869863 w340002, P O) : ∃ K₀ : IntermediateField ℚ ℂ, FiniteDimensional ℚ K₀ ∧
    (∀ K, K₀ ≤ K → P (w634662 ⊤ K)) ∧ w274932 fun _ V => ∀ K, K₀ ≤ K → P (w634662 V K) := by
  obtain ⟨E, u⟩ := w194048 h
  have := (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := w340002)).2 inferInstance
  obtain ⟨N, n0, hN⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ E
  have k := fun a (v : a ∈ E) => IntermediateField.subset_adjoin ℚ (Subtype.val '' (E : Set w340002)) ⟨a, v, rfl⟩
  refine ⟨_, IntermediateField.finiteDimensional_adjoin (forall_mem_image.2 fun a _ => a.2),
    fun K l => u _ fun a v => ⟨trivial, l (k a v)⟩, N.natAbs, Int.natAbs_pos.2 n0, fun p hp n V w K l => u _ fun a v =>
      ⟨(V.valuation_le_one_iff _).1 ?_, l (k a v)⟩⟩
  obtain ⟨b, e⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V)).1 ((hN a v).algebraMap (B := ℂ)).tower_top
  obtain ⟨x, y, c⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 fun d => n (Int.natCast_dvd.1 d)
  have : V.valuation (1 - x * p) = 1 := V.valuation.map_one_sub_of_lt (by
    rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right ((V.valuation_le_one_iff _).2 (intCast_mem V x)) zero_le w)
  rw [← one_mul (V.valuation _), ← this, ← map_mul, this, show (1 - x * p : ℂ) = y * N by
    exact_mod_cast sub_eq_of_eq_add' c.symm, mul_assoc, ← zsmul_eq_mul _ N, ← map_zsmul, ← e]
  exact V.valuation_le_one ((y : V) * b)
def w382937 (V : ValuationSubring ℂ) : Ideal (w634662 V ⊤) := (IsLocalRing.maximalIdeal V).comap
  (((algebraMap w340002 ℂ).comp (w634662 V ⊤).subtype).codRestrict V fun a => a.2.1)
theorem w753130 {a : w634662 V ⊤} : a ∈ w382937 V ↔ V.valuation (a.1 : ℂ) < 1 := V.valuation_lt_one_iff _
theorem w468822 : (w382937 V).IsMaximal := Ideal.isMaximal_iff.2 ⟨by simp [w753130], fun J a _ n u => by
  have v : V.valuation (a.1 : ℂ) = 1 := ((V.valuation_le_one_iff _).2 a.2.1).antisymm (not_lt.1 (mt w753130.2 n))
  convert J.mul_mem_left ⟨a.1⁻¹, (V.valuation_le_one_iff _).1 (by simp [v]), trivial⟩ u
  exact Subtype.ext (inv_mul_cancel₀ (show a.1 ≠ 0 from fun z => by simp [z] at v)).symm⟩
theorem w094216 {a : m.A V ⊤} : a ∈ m.v657442 V ⊤ ↔ a.1 ∈ w382937 V • (adjoin (w634662 V ⊤) (range m.z)).toSubmodule := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem _ u =>
      obtain ⟨b, u, e⟩ := u
      rw [e, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem_smul (r := ⟨b, (V.valuation_le_one_iff _).1 u.le, trivial⟩) (n := (1 : T.R)) (w753130.2 u)
        ((Subalgebra.mem_toSubmodule _).2 (one_mem _))
    | zero => exact zero_mem _
    | add _ _ _ _ u v => exact add_mem u v
    | smul a _ _ u => exact w998765 ((w884758 _ _).1 a.2) u
  obtain ⟨b, u, e⟩ := Submodule.smul_induction_on (p := fun f => ∃ b ∈ m.v657442 V ⊤, b.1 = f) h (fun r u n v =>
    ⟨_, Ideal.mul_mem_right ⟨n, (w884758 _ _).2 v⟩ _ (Ideal.subset_span (a := ⟨_, (w884758 _ _).2 (Subalgebra.algebraMap_mem _ r)⟩)
      ⟨r.1, w753130.1 u, rfl⟩), (Algebra.smul_def r n).symm⟩) fun _ _ ⟨b, u, e⟩ ⟨c, v, f⟩ => ⟨_, add_mem u v, congrArg₂ _ e f⟩
  exact Subtype.ext e ▸ u
theorem w011656 (c : m.κ →₀ ℕ) : aeval m.z (monomial c (1 : w340002)) = m.v454453 c := by simp [aeval_monomial, w558391.v454453]
theorem w481483 (I) : m.z (I 0) * m.J I ∈ adjoin w340002 (range m.z) := mul_mem (subset_adjoin ⟨_, rfl⟩) ((m.full _).1 (m.w353905 I))
theorem w750584 (x : T.X) (P : MvPolynomial m.κ w340002) : aeval (fun i => T.ev x (m.z i)) P = T.ev x (aeval m.z P) :=
  (comp_aeval_apply _ _ P).symm
theorem w844245 {ι : Type} [Fintype ι] {f : ι → T.R} (h : ∀ i, f i ∈ adjoin w340002 (range m.z)) {g : T.R}
    (hg : g ∈ adjoin w340002 (range m.z)) (z : ∀ x, (∀ i, T.ev x (f i) = 0) → T.ev x g = 0) {c} (u : c ∈ m.χ) :
    ∃ (N : ℕ) (a : ι → T.R), (∀ i, a i ∈ adjoin w340002 (range m.z)) ∧ (m.v454453 c * g) ^ N = ∑ i, a i * f i := by
  choose P p using fun i => w471619.1 (h i)
  obtain ⟨G, rfl⟩ := w471619.1 hg
  obtain ⟨N, e⟩ : monomial c 1 * G ∈ (Ideal.span (range P) ⊔ RingHom.ker (aeval (R := w340002) m.z)).radical :=
    (vanishingIdeal_zeroLocus_eq_radical (K := ℂ) _).le fun w v => by
      rw [map_mul, mul_eq_zero, or_iff_not_imp_left]
      intro n
      obtain ⟨x, rfl⟩ := (m.w715738 w).2 ⟨⟨c, u, fun i a e => n (by
        rw [aeval_monomial]
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero a (by simp [e, Finsupp.mem_support_iff.1 a])))⟩,
        fun Q q => v Q (Ideal.mem_sup_right q)⟩
      exact (w750584 m x G).trans (z x fun i => by
        rw [← p, ← w750584]; exact v _ (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)))
  obtain ⟨_, t, b, v, e⟩ := Submodule.mem_sup.1 e
  obtain ⟨a, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 t
  refine ⟨N, fun i => aeval m.z (a i), fun i => w471619.2 ⟨_, rfl⟩, ?_⟩
  simpa [p, w011656, RingHom.mem_ker.1 v] using congrArg (aeval m.z) e.symm
theorem w421220 : ∃ x, (∀ i, T.ev x (m.z i) ∈ w340002) := by
  obtain ⟨x⟩ : Nonempty T.X := by_contra fun n => one_ne_zero (w558381 (f := 1) fun x => (n ⟨x⟩).elim)
  obtain ⟨c, u, v⟩ := ((m.w715738 _).1 ⟨x, rfl⟩).1
  obtain ⟨w, w247127, w187560⟩ := v749107 m.z (P := monomial c (1 : w340002)) fun e => Finset.prod_ne_zero_iff.2 (fun i a => pow_ne_zero (c i) (v i a))
    (by simpa [aeval_monomial, Finsupp.prod, -Finset.prod_eq_zero_iff] using congrArg (T.ev x) e)
  obtain ⟨y, e⟩ := (m.w715738 fun i => w i).2 ⟨⟨c, u, fun i a e => w247127 (by
    rw [eval_monomial]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero a (by
      simp [show w i = 0 from Subtype.ext e, Finsupp.mem_support_iff.1 a])))⟩,
    fun Q q => (aeval_algebraMap_apply ℂ w Q).trans (by rw [show aeval w Q = 0 from w187560 Q q, map_zero])⟩
  exact ⟨y, fun i => congrFun e i ▸ (w i).2⟩
theorem w795709 {x : T.X} (h : m.v542217 w340002 x) : ∀ᶠ O in v869863 w340002, ∀ V K, O = w634662 V K → m.w300491 V x ∧ m.v542217 K x := by
  obtain ⟨c, u, v⟩ := ((m.w715738 _).1 ⟨x, rfl⟩).1
  refine (eventually_all.2 fun i => (w047497 (⟨_, h i⟩ : w340002)).and (w047497 (⟨_, h i⟩ : w340002)⁻¹)).mono ?_
  rintro _ a V K rfl
  refine ⟨⟨fun i => (a i).1.1, c, u, ?_⟩, fun i => (a i).1.2⟩
  simp only [w558391.v454453, Finsupp.prod, map_prod, map_pow]
  exact Finset.prod_eq_one fun i w => by
    rw [((V.valuation_le_one_iff (T.ev x (m.z i))).2 (a i).1.1).antisymm ((inv_le_one₀ (V.valuation.pos_iff.2 (v i w))).1
      ((map_inv₀ _ _).ge.trans ((V.valuation_le_one_iff (T.ev x (m.z i))⁻¹).2 (a i).2.1))), one_pow]
theorem w223990 (I) {g : T.R} (hg : g ∈ adjoin w340002 (range m.z)) : ∀ᶠ O in v869863 w340002, ∀ V K, O = w634662 V K → ∀ (a : m.A V K)
    (l : T.w220534 V K ≤ m.A V K) (y : Fin (T.n + 1) → m.A V K), a.1 = g * (m.z (I 0) * m.J I) → (∀ b, (y b).1 = m.z (I b)) →
      ∀ (L : Type) [CommRing L] [Algebra (m.A V K) L] [IsLocalization.Away a L],
        ((algebraMap (m.A V K) L).comp (eval₂Hom (Subring.inclusion l) y)).Etale := by
  by_cases h : g * (m.z (I 0) * m.J I) = 0
  · refine .of_forall fun _ V K _ a l y e _ L _ _ _ => ?_
    have := IsLocalization.subsingleton (M := .powers a) (S := L) ⟨1, (pow_one a).trans (Subtype.ext (e.trans h))⟩
    exact triv _
  obtain ⟨D, d1, d2, d3, w485701⟩ := w667821 m I (right_ne_zero_of_mul h)
  have n := (map_ne_zero_iff _ w644635).2 h
  let w := fun o : Option m.κ => o.elim (T.ι (g * (m.z (I 0) * m.J I)))⁻¹ fun i => T.ι (m.z i)
  have s := fun o => subset_adjoin (R := w340002) (mem_range_self (f := w) o)
  have s1 : ∀ f ∈ adjoin w340002 (range m.z), T.ι f ∈ adjoin w340002 (range w) := fun f u => (Subalgebra.mem_comap _
    (IsScalarTower.toAlgHom w340002 T.R T.Ω) f).1 (adjoin_le (range_subset_iff.2 fun i => (Subalgebra.mem_comap ..).2 (s (some i))) u)
  have all : ∀ (D) (S : Submodule (adjoin w340002 (range w)) T.Ω), w132905 (RingHom.id _) D → (∀ j, D (T.ι (m.z j)) ∈ S) →
      ∀ o, D (w o) ∈ S := fun D S d z => by
    have q : ∀ f ∈ adjoin w340002 (range m.z), D (T.ι f) ∈ S := fun f u => by
      induction u using Algebra.adjoin_induction with
      | mem _ u => exact u.elim fun i e => e ▸ z i
      | algebraMap c => exact (w707316 d c).symm ▸ zero_mem S
      | add _ _ _ _ u v => rw [map_add, d.1]; exact add_mem u v
      | mul _ _ a b u v =>
        rw [map_mul, d.2, mul_comm (D _)]
        exact add_mem (S.smul_mem ⟨_, s1 _ a⟩ v) (S.smul_mem ⟨_, s1 _ b⟩ u)
    rintro (_ | j)
    · have := d.2 _ _ ▸ (congrArg D (mul_inv_cancel₀ n)).trans d.v122109
      convert S.smul_mem ⟨_, neg_mem (mul_mem (s none) (s none))⟩ (q _ (mul_mem hg (w481483 m I)))
      refine mul_left_cancel₀ n ((eq_neg_of_add_eq_zero_left this).trans ?_)
      show -(_ * (T.ι _)⁻¹) = _ * (-((T.ι _)⁻¹ * (T.ι _)⁻¹) * _)
      field_simp
    · exact z j
  refine (w824321 (fun b => T.ι (m.z (I b))) w (fun b => s (some _)) D d1 (fun b => w707316 (d1 b)) d2 (fun b o =>
    (Submodule.mem_one.1 (all _ 1 (d1 b) (fun j => (d3 b j).elim fun r u => Submodule.mem_one.2
      ⟨⟨_, mul_mem (s none) (s1 _ (mul_mem hg u.1))⟩, ?_⟩) o)).elim fun a e => e ▸ a.2)
    fun D' d z => all D' ⊥ d (w485701 D' d z)).mono ?_
  · show (T.ι _)⁻¹ * _ = _
    rw [inv_mul_eq_iff_eq_mul₀ n, map_mul, ← u.2, map_mul _ g, mul_assoc]
  rintro _ u V K rfl a l y e e' L _ _ _
  obtain ⟨β, w747348, w583709, w462446⟩ := v807956 (IsScalarTower.toAlgHom w340002 T.R T.Ω) w644635 m.z (A := m.A V K) (w884758 _) a (e.trans_ne h) L
  obtain ⟨α, hα⟩ := v236714 (algebraMap w340002 T.R).injective (T.w220534 V K).subtype fun c => c.2.imp fun _ v => v.2
  rw [e] at w462446
  exact u _ L _ α β (fun c d v => Subtype.ext ((hα c).symm.trans ((congrArg _ v).trans (hα d)))) w747348 (fun c =>
    ⟨fun ⟨d, v⟩ => d.2.elim fun c' t => (algebraMap w340002 T.R).injective (t.2.trans ((hα d).symm.trans (congrArg _ v))) ▸ t.1,
      fun v => ⟨⟨_, c, v, rfl⟩, (algebraMap w340002 T.R).injective (hα _)⟩⟩) w462446
    (fun c => (w583709 _).trans (congrArg T.ι ((congrArg Subtype.val (eval₂Hom_C _ _ c)).trans (hα c).symm)))
    fun b => (w583709 _).trans (congrArg T.ι ((congrArg Subtype.val (eval₂Hom_X' _ _ b)).trans (e' b)))
theorem w265628 : ∃ π : Matrix (Fin (T.n + 1)) m.κ ℤ, ∀ x, x = π.map (Int.cast : ℤ → T.R) *ᵥ m.z →
    (∀ i, x i ∈ adjoin w340002 (range m.z)) ∧ AlgebraicIndependent w340002 x ∧ ∀ i, IsIntegral (adjoin w340002 (range x)) (m.z i) := by
  obtain ⟨r, x, a, b, c⟩ := w011672 (k := w340002) m.z
  obtain ⟨y, -⟩ := w421220 m
  obtain ⟨I, h, -⟩ := m.w729444 y
  obtain ⟨D, d1, d2, -, w485701⟩ := w667821 m I fun e => h (by rw [e, map_zero])
  have i : AlgebraicIndependent w340002 fun b => m.z (I b) := .of_comp (IsScalarTower.toAlgHom w340002 T.R T.Ω)
    (w495463 D (fun b => (d1 b).v665726) fun b => (d1 b).v481252 (w707316 (d1 b)) _ fun j => (d2 b j).trans (by
      simp only [pderiv_X, Pi.single_apply]
      split_ifs <;> simp))
  have s : ∀ (S : Subalgebra w340002 T.R), (∀ j, m.z j ∈ S) → ∀ i, x i ∈ S := fun S u i =>
    (Submodule.span_le (p := S.toSubring.toAddSubgroup.toIntSubmodule)).2 (range_subset_iff.2 u) (a i)
  obtain rfl : r = T.n + 1 := le_antisymm (v728609 b (s ((Subalgebra.algebraicClosure _ T.R).restrictScalars w340002) fun j =>
    w320139 T.ι w644635 i fun D' d z => w485701 D' d z j)) (v728609 i fun j => (c _).isAlgebraic)
  choose π e using fun i => (Submodule.mem_span_range_iff_exists_fun ℤ).1 (a i)
  refine ⟨of π, fun x' e' => ?_⟩
  obtain rfl : x' = x := e'.trans (funext fun i => (Finset.sum_congr rfl fun j _ => (zsmul_eq_mul _ _).symm).trans (e i))
  exact ⟨s _ fun j => subset_adjoin ⟨j, rfl⟩, b, c⟩
theorem v275329 {c} (h1 : ∀ I, m.z (I 0) * m.J I ∈ m.A V K) (h2 : ∃ (N : ℕ) (a : (Fin (T.n + 1) → m.κ) → m.A V K),
      m.v454453 c ^ N = ∑ I, (a I).1 * (m.z (I 0) * m.J I)) (h3 : ∀ I (a : m.A V K) (l : T.w220534 V K ≤ m.A V K)
      (y : Fin (T.n + 1) → m.A V K), a.1 = m.v454453 c * (m.z (I 0) * m.J I) → (∀ b, (y b).1 = m.z (I b)) →
      ∀ (L : Type) [CommRing L] [Algebra (m.A V K) L] [IsLocalization.Away a L],
        ((algebraMap (m.A V K) L).comp (eval₂Hom (Subring.inclusion l) y)).Etale)
    (a : m.A V K) (l : T.w220534 V K ≤ m.A V K) (e : a.1 = m.v454453 c) :
    ((algebraMap (m.A V K) (Localization.Away a)).comp (Subring.inclusion l)).Smooth := by
  obtain ⟨N, b, hb⟩ := h2
  refine RingHom.Smooth.ofLocalizationSpanTarget _ (range fun I => algebraMap (m.A V K) _ ⟨_, h1 I⟩)
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_range_iff_exists_fun.2 ⟨fun I => algebraMap _ _ (b I), ?_⟩)
      ((IsLocalization.Away.algebraMap_isUnit a).pow N)) ?_
  · rw [← map_pow, show a ^ N = ∑ I, b I * ⟨_, h1 I⟩ from Subtype.ext (by simpa [e] using hb), map_sum]
    simp only [map_mul]
  rintro ⟨_, I, rfl⟩
  have := IsLocalization.Away.mul' (Localization.Away a) 
    (Localization.Away (algebraMap (m.A V K) (Localization.Away a) ⟨_, h1 I⟩)) a ⟨_, h1 I⟩
  have := RingHom.Smooth.comp (f := C) (RingHom.smooth_algebraMap.2 inferInstance) ((RingHom.etale_iff_formallyUnramified_and_smooth _).1
    (h3 I (a * ⟨_, h1 I⟩) l (fun b => ⟨_, Subring.subset_closure (.inr ⟨I b, rfl⟩)⟩) (congrArg (· * _) e) (fun _ => rfl)
      (Localization.Away (algebraMap (m.A V K) (Localization.Away a) ⟨_, h1 I⟩)))).2
  rwa [RingHom.comp_assoc, eval₂Hom_comp_C] at this

theorem w946033 : w536639 := fun T m => by
  have := charZero_of_injective_algebraMap (algebraMap w340002 T.R).injective
  obtain ⟨π, hπ⟩ := w265628 m
  obtain ⟨x1, w838305, w862646⟩ := hπ _ rfl
  generalize hx : π.map (Int.cast : ℤ → T.R) *ᵥ m.z = x at x1 w838305 w862646
  have := IsIntegrallyClosed.of_equiv w838305.aevalEquiv.toRingEquiv
  obtain ⟨s, hs⟩ := v418731 m.z w862646
  have s1 : IsIntegral (adjoin w340002 (range x)) (∑ i, s i • m.z i) := IsIntegral.sum _ fun i _ => (w862646 i).zsmul _
  have s2 : ∑ i, s i • m.z i ∈ adjoin w340002 (range m.z) := sum_mem fun i _ => zsmul_mem (subset_adjoin (mem_range_self i)) _
  generalize hy : ∑ i, s i • m.z i = y at hs s1 s2
  let e := w838305.mvPolynomialOptionEquivPolynomialAdjoin
  have e1 : ∀ f, Polynomial.aeval y (e f) = aeval (fun o : Option _ => o.elim y x) f :=
    DFunLike.congr_fun (w838305.aeval_comp_mvPolynomialOptionEquivPolynomialAdjoin y)
  have e2 : ∀ f ∈ adjoin (adjoin w340002 (range x)) {y}, f ∈ adjoin w340002 (range fun o : Option _ => o.elim y x) := fun f u =>
    ((Algebra.adjoin_singleton_eq_range_aeval _ y).le u).elim fun Q v => w471619.2 ⟨e.symm Q, by
      rw [← e1, e.apply_symm_apply]; exact v⟩
  have lo : ∀ q : Polynomial (adjoin w340002 (range x)), q.degree < (minpoly (adjoin w340002 (range x)) y).degree →
      Polynomial.aeval y q = 0 → q = 0 := fun q l z =>
    Polynomial.eq_zero_of_dvd_of_degree_lt (minpoly.isIntegrallyClosed_dvd s1 z) l
  have w109557 := fun z => Polynomial.derivative_ne_zero.2 (minpoly.natDegree_pos s1).ne'
    (lo _ (Polynomial.degree_derivative_lt (minpoly.ne_zero s1)) z)
  have D1 := e2 _ (Polynomial.aeval_mem_adjoin_singleton _ y (p := (minpoly (adjoin w340002 (range x)) y).derivative))
  have le : ∀ o : Option _, o.elim y x ∈ adjoin w340002 (range m.z) := Option.rec s2 x1
  obtain ⟨S, S1, -, w649985⟩ := v989340 m.z (zero_mem (adjoin w340002 _))
  obtain ⟨x₀, r₀⟩ := w421220 m
  choose! N a a1 a2 using fun c (u : c ∈ m.χ) => w844245 m (w481483 m) (one_mem _)
    (fun x z => (m.w729444 x).elim fun I v => (v.1 (z I)).elim) u
  obtain ⟨K₀, w450000, w456038, N₀, n0, w475049⟩ := w755041 ((((w844389 _ m.z ((MulEquiv.irreducible_iff e.symm).2 (minpoly.irreducible s1))
    (fun f => by rw [← e1, minpoly.isIntegrallyClosed_dvd_iff s1, ← map_dvd_iff e, e.apply_symm_apply]) le D1 w109557
    fun i => e2 _ (hs i)).and ((v558972 m.z (adjoin_le (range_subset_iff.2 le) D1) w109557).and
      (v558972 m.z (one_mem _) one_ne_zero))).and (w649985.and (w795709 m r₀))).and
    ((((eventually_all_finset m.χ).2 fun c u => eventually_all.2 fun I => (w223990 m I (w471619.2 ⟨_, w011656 m c⟩)).and
      (w604303 (a1 c u I))).and (eventually_all.2 fun I => w604303 ((m.full _).1 (m.w353905 I)))).and
      ((w035681 _ (minpoly.monic s1)).and (eventually_all.2 fun i => (w182879 (w862646 i)).and (w604303 (e2 _ (hs i)))))))
  have fr : ∀ {V K}, (S ⊆ adjoin (w634662 V K) (range m.z) ∧ ∀ a ∈ adjoin (w634662 V K) (range m.z), ∃ c ∈ adjoin (w634662 V K) (range m.z),
      a - 0 * c ∈ Submodule.span (w634662 V K) S) → ∀ f, f ∈ m.A V K ↔ f ∈ Submodule.span (w634662 V K) S := fun h f =>
    (w884758 _ f).trans ⟨fun u => (h.2 f u).elim fun _ v => by simpa using v.2,
      fun u => (Subalgebra.mem_toSubmodule _).1 ((Submodule.span_le (p := Subalgebra.toSubmodule _)).2 h.1 u)⟩
  have w309973 : ∀ K, K₀ ≤ K → FiniteDimensional ℚ K → m.v282432 K := fun K l f => ⟨f, fun t u => v957874 (O := w634662 ⊤ K)
    ⟨exists_pair_ne _, mul_comm, fun {b} n => ⟨⟨b.1⁻¹, trivial, K.inv_mem b.2.2⟩,
      Subtype.ext (mul_inv_cancel₀ fun z => n (Subtype.ext z))⟩⟩ S1 fun f v => (fr (w456038 K l).1.2.1 f).1 (u v)⟩
  refine ⟨K₀, π, s, w309973 _ le_rfl w450000, fun K l f => ⟨w309973 K l f, ?_⟩⟩
  obtain ⟨N₁, n1, w036286⟩ := w420516 K
  refine ⟨N₀ * N₁, mul_pos n0 n1, fun p hp n V v => ?_⟩
  replace w475049 := fun K' (l' : K ≤ K') => w475049 p hp (fun d => n (d.mul_right _)) V v K' (l.trans l')
  clear w456038 w309973 w649985
  have g1 : ∀ K', K ≤ K' → ∀ I, m.J I ∈ m.A V K' := fun K' l' I => (w884758 _ _).2 ((w475049 K' l').2.1.2 I)
  have g2 : ∀ K', K ≤ K' → ∀ c ∈ m.χ, ∃ (N : ℕ) (a : (Fin (T.n + 1) → m.κ) → m.A V K'),
      m.v454453 c ^ N = ∑ I, (a I).1 * (m.z (I 0) * m.J I) := fun K' l' c u =>
    ⟨N c, fun I => ⟨_, (w884758 _ _).2 ((w475049 K' l').2.1.1 c u I).2⟩, by simpa using a2 c u⟩
  obtain ⟨p1, p2, w042049⟩ := (w475049 ⊤ le_top).1.1
  replace p2 := p2 _ w468822.ne_top
  obtain ⟨w087246, w105579⟩ := (w475049 K le_rfl).2.2
  obtain ⟨Q, w413276, w565278⟩ := w087246 _ fun f => (w884758 (V := V) (K := K) _ f).2
  refine ⟨⟨v, w036286 p hp (fun d => n (d.mul_left _)) V v⟩, ⟨fun t => w042049 _ w468822.ne_top ((w094216 m (a := 1)).1 (t.ge trivial)),
    fun {a b} u => (p1 _ w468822 _ ((w884758 _ _).1 a.2) _
    ((w884758 _ _).1 b.2) ((w094216 m).1 u)).imp (w094216 m).2 (w094216 m).2⟩, fun K' l' c u => v275329 m
      (fun I => mul_mem (Subring.subset_closure (.inr ⟨_, rfl⟩)) (g1 K' l' I)) (g2 K' l' c u)
      fun I => ((w475049 K' l').2.1.1 c u I).1 V K' rfl, ⟨g1 K le_rfl, g2 K le_rfl⟩, ⟨x₀, ((w475049 K le_rfl).1.2.2 V K rfl).1⟩,
    fun K' l' c u I a l y e e' => ((w475049 K' l').2.1.1 c u I).1 V K' rfl a l y e e' _,
    ⟨S, S1, fun K' l' f => (fr (w475049 K' l').1.2.1 f).trans (w395834 _ S f).symm⟩, ?_⟩
  rw [hx, hy]
  refine ⟨w838305, fun i => (w105579 i).1 _ fun f => (w884758 _ f).2, fun D d => ?_⟩
  obtain ⟨j, hj⟩ := v236714 (α := algebraMap (adjoin w340002 (range x)) T.R) Subtype.val_injective
    (algebraMap (Subring.closure ((T.w220534 V K : Set T.R) ∪ range x)) T.R) fun f => ⟨⟨_, w750255 ((w884758 _ _).1 f.2)⟩, rfl⟩
  have w630743 : ∀ q, Polynomial.aeval y (Polynomial.map j q) = Polynomial.aeval y q := fun q => by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, show RingHom.comp _ j = _ from RingHom.ext hj, Polynomial.aeval_def]
  have w367541 : Injective j := fun f g w => Subtype.ext ((hj f).symm.trans ((congrArg _ w).trans (hj g)))
  have w030712 : Q.map j = minpoly (adjoin w340002 (range x)) y := Polynomial.map_injective _ Subtype.val_injective (by
    rw [← w413276, Polynomial.map_map, show RingHom.comp _ j = _ from RingHom.ext hj])
  rw [← minpoly.unique' _ y w565278 (by rw [← w630743, w030712, minpoly.aeval]) fun q w => or_iff_not_imp_left.2 fun z t => z
    ((Polynomial.map_eq_zero_iff w367541).1 (lo _ (by
      rwa [← w030712, Polynomial.degree_map_eq_of_injective w367541, Polynomial.degree_map_eq_of_injective w367541]) ((w630743 q).trans t))),
    ← w630743, ← Polynomial.derivative_map, w030712] at d
  refine ⟨fun t => p2 (d ▸ (w094216 m).1 t), fun i => ?_⟩
  rw [d]
  have u := (w105579 i).2
  have w277002 := fun f (t : f ∈ (T.w220534 V K : Set T.R) ∪ range x) => (adjoin (Subring.closure _) {y}).algebraMap_mem
    ⟨f, Subring.subset_closure t⟩
  generalize _ * m.z i = f at u ⊢
  induction u using Algebra.adjoin_induction with
  | mem _ u =>
    obtain ⟨_ | b, rfl⟩ := u
    exacts [subset_adjoin rfl, w277002 _ (.inr ⟨b, rfl⟩)]
  | algebraMap c => exact w277002 _ (.inl ⟨c.1, c.2, rfl⟩)
  | add _ _ _ _ u v => exact add_mem u v
  | mul _ _ _ _ u v => exact mul_mem u v

end w581521.w397618.w858269

import P.M20373
import P.M00438

set_option autoImplicit false
noncomputable section
namespace w581521.w260135.X
open LieAlgebra LieModule Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {𝔤 𝔲 V : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieRing 𝔲] [LieAlgebra ℂ 𝔲] [AddCommGroup V] [Module ℂ V]
  {𝔥 : LieSubalgebra ℂ 𝔲} {𝓜 : Set 𝔲} {I J : LieIdeal ℂ 𝔲} {x y z μ : 𝔲}

theorem w684624 [IsKilling ℂ 𝔲] (h : ∀ y : 𝔲, ⁅x, y⁆ = 0) : x = 0 := (IsKilling.ker_killingForm_eq_bot ℂ 𝔲).le (LinearMap.ext fun y => by
  rw [killingForm_apply_apply, show LieAlgebra.ad ℂ 𝔲 x = 0 from LinearMap.ext h]; simp)
theorem v784864 [FiniteDimensional ℂ V] (D : w007618 𝔥 𝓜) (ρ : 𝔲 →ₗ⁅ℂ⁆ End ℂ V) (s : ∀ μ ∈ 𝓜, ∀ x, ⁅μ, x⁆ = x ∨ ⁅μ, x⁆ = -x → ρ x ^ 2 = 0)
    {S : Subalgebra ℂ (End ℂ V)} (h : ∀ x ∈ 𝔥, ρ x ∈ S) (x : 𝔲) : ρ x ∈ S := by
  let e := LinearMap.toMatrixAlgEquiv (finBasis ℂ V)
  simpa using Algebra.adjoin_le (S := S.comap e.symm.toAlgHom) (Set.image_subset_iff.2 fun x m => by simpa using h x m)
    (D.alg _ (e.toAlgHom.toLieHom.comp ρ) (fun μ m x k => (map_pow e _ _).symm.trans ((congrArg e (s μ m x k)).trans (map_zero e))) x)
theorem w105234 [IsKilling ℂ 𝔲] (D : w007618 𝔥 𝓜) (h : ∀ y ∈ 𝔥, ⁅x, y⁆ = 0) : x = 0 :=
  let ⟨m, ρ, s, i⟩ := D.w085426
  w684624 fun y => (map_eq_zero_iff ρ i).1 ((ρ.map_lie x y).trans (sub_eq_zero.2 (Algebra.adjoin_le (S := Subalgebra.centralizer ℂ {ρ x})
    (Set.image_subset_iff.2 fun y k _ e => e ▸ sub_eq_zero.1 ((ρ.map_lie x y).symm.trans (by rw [h y k, map_zero])))
    (D.alg m ρ s y) _ rfl)))
variable (𝔥) in
def w682062 : Prop := ∀ t : 𝔲 →ₗ⁅ℂ⁆ 𝔲, (∀ x ∈ 𝔥, t x = x) → ∀ x, t x = x
theorem w682062.rel (r : w682062 𝔥) {R : 𝔲 → 𝔲 → Prop} (a : ∀ (c : ℂ) x y x' y', R x y → R x' y' → R (c • x + x') (c • y + y') ∧ R ⁅x, x'⁆ ⁅y, y'⁆)
    (e : ∀ x, ∃ y, R x y) (u : ∀ y, R 0 y → y = 0) (h : ∀ x ∈ 𝔥, R x x) (k : R x y) : y = x := by
  choose t e using e
  replace u : ∀ x y, R x y → t x = y := fun x y k => sub_eq_zero.1 (u _ (by simpa [sub_eq_neg_add] using (a (-1) _ _ _ _ k (e x)).1))
  exact (u x y k).symm.trans (r ⟨⟨⟨t, fun x y => u _ _ (by simpa using (a 1 _ _ _ _ (e x) (e y)).1)⟩, fun c x => u _ _
    (by simpa using (a c _ _ _ _ (e x) (h 0 𝔥.zero_mem)).1)⟩, fun {x y} => u _ _ (a 1 _ _ _ _ (e x) (e y)).2⟩ (fun x m => u x x (h x m)) x)
theorem v694194 (c : ℂ) {x' y' : 𝔲} (a : x - x' ∈ I) (b : y - y' ∈ I) : c • x + y - (c • x' + y') ∈ I ∧ ⁅x, y⁆ - ⁅x', y'⁆ ∈ I :=
  ⟨by rw [add_sub_add_comm, ← smul_sub]; exact add_mem (I.smul_mem c a) b, by
    simpa using add_mem (lie_mem_left ℂ 𝔲 I _ y a) (lie_mem_right ℂ 𝔲 I x' _ b)⟩
theorem w881442 (c : ∀ y : 𝔲, ⁅μ, ⁅μ, ⁅μ, y⁆⁆⁆ = ⁅μ, y⁆) (m : μ ∈ 𝔥) {W : Submodule ℂ 𝔲}
    (h : ∀ y ∈ 𝔥, (⁅μ, y⁆ = y ∨ ⁅μ, y⁆ = -y) ∨ ⁅μ, y⁆ = 0 → y ∈ W) (k : y ∈ 𝔥) : y ∈ W := by
  have a := 𝔥.lie_mem m k
  have b := 𝔥.lie_mem m a
  convert add_mem (W.smul_mem 2⁻¹ (add_mem (h _ (add_mem b a) (by simp [c, add_comm])) (h _ (sub_mem b a) (by simp [c]))))
    (h _ (sub_mem k b) (by simp [c])) using 1
  module
section
variable [FiniteDimensional ℂ 𝔲] [IsKilling ℂ 𝔲]
theorem w732350 (a : x ∈ I) (b : x ∈ Iᶜ) : x = 0 := (inf_compl_eq_bot (a := I)).le ⟨a, b⟩
theorem v888293 (a : x ∈ I) (b : y ∈ Iᶜ) : ⁅x, y⁆ = 0 := w732350 (lie_mem_left ℂ 𝔲 I _ y a) (lie_mem_right ℂ 𝔲 _ x _ b)
variable (I) in
theorem v989340 (x : 𝔲) : ∃ y ∈ I, x - y ∈ Iᶜ :=
  let ⟨y, a, _, b, e⟩ := (LieSubmodule.mem_sup _ _ x).1 ((sup_compl_eq_top (x := I)).ge trivial); ⟨y, a, by simpa [← e]⟩
theorem w950970 (h : ∀ y ∈ I, ⁅y, x⁆ = 0) : x ∈ Iᶜ := by
  obtain ⟨y, a, b⟩ := v989340 I x
  rwa [show y = 0 from w684624 fun z => ?_, sub_zero] at b
  obtain ⟨w, c, d⟩ := v989340 I z
  have := v888293 c b
  rw [lie_sub, h w c, zero_sub, lie_skew] at this
  simpa [this] using v888293 a d
theorem w129671 : IsKilling ℂ I := ⟨eq_bot_iff.2 fun x a => Subtype.ext ((IsKilling.ker_killingForm_eq_bot ℂ 𝔲).le (LinearMap.ext fun z => by
  obtain ⟨y, b, c⟩ := v989340 I z
  have := (LieIdeal.mem_killingCompl ℂ _ _).1 a ⟨y, b⟩ trivial
  rw [I.killingForm_eq ℂ 𝔲] at this
  rw [← sub_add_cancel z y, map_add, traceForm_comm _ _ _ _ y, show traceForm ℂ 𝔲 𝔲 y x = 0 from this, killingForm_apply_apply,
    show LieAlgebra.ad ℂ 𝔲 x ∘ₗ LieAlgebra.ad ℂ 𝔲 (z - y) = 0 from LinearMap.ext fun w => v888293 x.2 (lie_mem_left ℂ 𝔲 _ _ w c)]
  simp))⟩
variable (I) in
theorem w314679 : ∃ π : 𝔲 →ₗ⁅ℂ⁆ I, (∀ x : 𝔲, x - (π x).1 ∈ Iᶜ) ∧ Function.Surjective π := by
  choose π a b using v989340 I
  have u : ∀ (x : 𝔲) (y : I), x - y.1 ∈ Iᶜ → ⟨π x, a x⟩ = y := fun x y k => Subtype.ext (sub_eq_zero.1 (w732350 (sub_mem (a x) y.2)
    (by simpa using sub_mem k (b x))))
  exact ⟨⟨⟨⟨fun x => ⟨π x, a x⟩, fun x y => u _ _ (by simpa using (v694194 1 (b x) (b y)).1)⟩, fun c x => u _ _
    (by simpa [smul_sub] using Iᶜ.smul_mem c (b x))⟩, fun {x y} => u _ _ (v694194 1 (b x) (b y)).2⟩, b, fun y => ⟨y, u _ _ (by simp)⟩⟩
theorem gen (c : ∀ y : 𝔲, ⁅μ, ⁅μ, ⁅μ, y⁆⁆⁆ = ⁅μ, y⁆) (h : ∀ y, ⁅μ, y⁆ = y ∨ ⁅μ, y⁆ = -y → y ∈ 𝔥) :
    ∀ x ∈ LieSubmodule.lieSpan ℂ 𝔲 {μ}, x ∈ 𝔥 := by
  let K := LieSubalgebra.lieSpan ℂ 𝔲 {y | ⁅μ, y⁆ = y ∨ ⁅μ, y⁆ = -y}
  let J : LieIdeal ℂ 𝔲 := ⟨K.toSubmodule, fun {x y} m => (K.mem_normalizer_iff x).1 (w881442 (𝔥 := ⊤) (W := K.normalizer.toSubmodule) c
    trivial (fun x _ k => k.elim (fun k => K.le_normalizer (LieSubalgebra.subset_lieSpan k)) fun k =>
      (K.mem_normalizer_iff x).2 fun y m => by
      induction m using LieSubalgebra.lieSpan_induction with
      | mem y m => exact LieSubalgebra.subset_lieSpan (m.imp (fun e => by rw [leibniz_lie, k, e]; simp) fun e => by
          rw [leibniz_lie, k, e]; simp)
      | zero => simp
      | add _ _ _ _ u v => rw [lie_add]; exact add_mem u v
      | smul _ _ _ u => rw [lie_smul]; exact K.smul_mem _ u
      | lie _ _ s t u v => rw [leibniz_lie]; exact add_mem (K.lie_mem u t) (K.lie_mem s v)) trivial) y m⟩
  obtain ⟨y, a, b⟩ := v989340 J μ
  refine fun x m => LieSubalgebra.lieSpan_le.2 h ((LieSubmodule.lieSpan_le (N := J)).2 (Set.singleton_subset_iff.2 ?_) m)
  refine (sub_eq_zero.1 (w684624 fun w => w732350 ?_ (lie_mem_left ℂ 𝔲 _ _ w b))).symm ▸ a
  rw [sub_lie]
  exact sub_mem (w881442 (𝔥 := ⊤) (W := K.toSubmodule.comap (LieAlgebra.ad ℂ 𝔲 μ)) c trivial (fun w _ k => k.elim (fun k => J.lie_mem
    (LieSubalgebra.subset_lieSpan k)) fun k => Submodule.mem_comap.2 (Set.mem_of_eq_of_mem k K.zero_mem)) trivial)
    (lie_mem_left ℂ 𝔲 J _ w a)
theorem w895919 (r : w682062 𝔥) (n : ∀ I : LieIdeal ℂ 𝔲, (∀ x ∈ I, x ∈ 𝔥) → I = ⊥) (l : J ≤ Iᶜ) (a : ∀ y ∈ I, ∃ h ∈ 𝔥, h - y ∈ Iᶜ)
    (b : ∀ y ∈ J, ∃ h ∈ 𝔥, h - y ∈ I) (m : x ∈ J) : x = 0 := by
  have k : ∀ y ∈ J, ∀ k ∈ 𝔥, k ∈ Iᶜ → ⁅y, k⁆ ∈ 𝔥 := fun y m k u v => by
    obtain ⟨h, s, t⟩ := b y m
    exact sub_eq_zero.1 ((sub_lie h y k).symm.trans (v888293 t v)) ▸ 𝔥.lie_mem s u
  have o := n ⟨𝔥.toSubmodule ⊓ J.toSubmodule, fun {x z} u => ⟨by
    obtain ⟨y, s, t⟩ := v989340 J x
    have := v888293 u.2 t
    rw [← lie_skew, neg_eq_zero, sub_lie, sub_eq_zero] at this
    exact this ▸ k y s z u.1 (l u.2), J.lie_mem u.2⟩⟩ fun _ u => u.1
  refine (r.rel (R := fun x y => y - x ∈ J ∧ ∃ h ∈ 𝔥, h - x ∈ Iᶜ ∧ h - y ∈ Jᶜ) (fun c x y x' y' ⟨s, h, t, u, v⟩ ⟨s', h', t', u', v'⟩ =>
    ⟨⟨(v694194 c s s').1, _, add_mem (𝔥.smul_mem c t) t', (v694194 c u u').1, (v694194 c v v').1⟩, (v694194 c s s').2, _, 𝔥.lie_mem t t', (v694194 c u u').2,
      (v694194 c v v').2⟩) (fun x => ?_) (fun y ⟨s, h, t, u, v⟩ => w732350 (sub_zero y ▸ s) ?_) (fun x m => ⟨by simp, x, m, by simp⟩)
    ⟨by simpa, 0, 𝔥.zero_mem, by simpa using l m, by simp⟩).symm
  · obtain ⟨y, s, t⟩ := v989340 I x
    obtain ⟨h, u, v⟩ := a y s
    obtain ⟨w, p, q⟩ := v989340 J (h - x)
    exact ⟨x + w, by simpa, h, u, by simpa using sub_mem v t, by rwa [← sub_sub]⟩
  · simpa using sub_mem (w950970 fun w p => o.le ⟨k w p h t (sub_zero h ▸ u), lie_mem_left ℂ 𝔲 J _ h p⟩) v
end
variable [FiniteDimensional ℂ 𝔤] {a : 𝔤}
local notation "𝕎" => End.maxGenEigenspace (toEnd ℂ 𝔤 𝔤 a)
variable (a) in
theorem w320271 {f g : 𝔤 →ₗ[ℂ] V} (h : ∀ c, ∀ y ∈ 𝕎 c, y ≠ 0 → f y = g y) (y : 𝔤) : f y = g y :=
  (iSup_le fun c y m => (em (y = 0)).elim (fun e => by simp [e]) (h c y m) : _ ≤ f.eqLocus g)
    ((End.iSup_maxGenEigenspace_eq_top _).ge trivial)
theorem w236211 (φ : ℂ →+ ℂ) (h : ∀ c, ∀ y ∈ 𝕎 c, y ≠ 0 → ∃ n : ℤ, φ c = n) : ∃ τ : 𝔤 →ₗ⁅ℂ⁆ 𝔤, (∀ y, τ (τ y) = y) ∧
    ∀ c (n : ℤ), φ c = n → ∀ y ∈ 𝕎 c, τ y = (-1 : ℂ) ^ n • y := by
  classical
  have d := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (toEnd ℂ 𝔤 𝔤 a).independent_maxGenEigenspace
    (End.iSup_maxGenEigenspace_eq_top _)
  obtain ⟨τ, t⟩ : ∃ τ : End ℂ 𝔤, ∀ c (n : ℤ), φ c = n → ∀ y ∈ 𝕎 c, τ y = (-1 : ℂ) ^ n • y := by
    let B := d.collectedBasis fun c => finBasis ℂ _
    refine ⟨B.constr ℂ fun j => Complex.exp (φ j.1 * (Real.pi * Complex.I)) • B j, fun c n e y m => LinearMap.congr_fun
      ((finBasis ℂ (𝕎 c)).ext (f₁ := B.constr ℂ _ ∘ₗ (𝕎 c).subtype) (f₂ := (-1 : ℂ) ^ n • (𝕎 c).subtype) fun i => ?_) ⟨y, m⟩⟩
    have k : B ⟨c, i⟩ = (𝕎 c).subtype (finBasis ℂ _ i) := congrFun (d.collectedBasis_coe _) _
    rw [LinearMap.comp_apply, LinearMap.smul_apply, ← k, B.constr_basis, e, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  refine ⟨⟨τ, fun {x y} => w320271 a (f := τ ∘ₗ LieAlgebra.ad ℂ 𝔤 x) (g := LieAlgebra.ad ℂ 𝔤 (τ x) ∘ₗ τ) (fun c y m n => ?_) y⟩,
    w320271 a (f := τ ∘ₗ τ) (g := .id) fun c y m n => ?_, t⟩ <;> obtain ⟨n, e⟩ := h c y m n
  · refine (congrArg τ (lie_skew x y).symm).trans (((map_neg τ _).trans (congrArg _ (w320271 a (f := τ ∘ₗ LieAlgebra.ad ℂ 𝔤 y)
      (g := LieAlgebra.ad ℂ 𝔤 (τ y) ∘ₗ τ) (fun c' x m' n' => ?_) x))).trans (lie_skew _ _))
    obtain ⟨n', e'⟩ := h c' x m' n'
    simp [t c n e y m, t c' n' e' x m', t _ (n + n') (by simp [e, e']) _ (lie_mem_maxGenEigenspace_toEnd m m'), zpow_add₀, smul_smul,
      mul_comm]
  · simp [t c n e y m, smul_smul, ← mul_zpow]
theorem w344779 (h : killingForm ℂ 𝔤 a a ≠ 0) : ∃ φ : ℂ →+ ℂ, (∀ c, ∀ y ∈ 𝕎 c, y ≠ 0 → ∃ n : ℤ, φ c = n) ∧
    ∃ c, ∃ y ∈ 𝕎 c, y ≠ 0 ∧ ∃ n : ℤ, Odd n ∧ φ c = n := by
  obtain ⟨S, s⟩ := (WellFoundedGT.finite_ne_bot_of_iSupIndep (toEnd ℂ 𝔤 𝔤 a).independent_maxGenEigenspace).exists_finset
  simp only [Set.mem_setOf_eq, Submodule.ne_bot_iff] at s
  obtain ⟨c, m, n⟩ : ∃ c ∈ S, c ≠ 0 := by_contra fun n => h (LinearMap.isNilpotent_trace_of_isNilpotent
    ((Commute.refl _).isNilpotent_mul_left (End.isNilpotent_iff_of_finite.2 fun y => by
      simpa using (End.mem_maxGenEigenspace _ _ _).1 ((iSup_le fun c y m => by_contra fun k => n ⟨c, (s c).2 ⟨y, m, fun z =>
        k (z ▸ zero_mem _)⟩, fun z => k (z ▸ m)⟩ : ⨆ c, 𝕎 c ≤ 𝕎 0) ((End.iSup_maxGenEigenspace_eq_top _).ge
        (Submodule.mem_top (x := y))))))).eq_zero
  obtain ⟨φ, e⟩ := not_forall.1 (mt (forall_dual_apply_eq_zero_iff ℚ c).1 n)
  obtain ⟨⟨N, n0⟩, k⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) S φ
  choose! z k using k
  obtain ⟨g, g1, g2⟩ := Finset.extract_gcd z ⟨c, m⟩
  have d : ((S.gcd z : ℤ) : ℚ) ≠ 0 := fun q => smul_ne_zero (nonZeroDivisors.ne_zero n0) e (by rw [← k c m, g1 c m]; simp [q])
  have v : ∀ c ∈ S, ((N / (S.gcd z : ℤ) * φ c : ℚ) : ℂ) = g c := fun c m => by
    rw [div_mul_eq_mul_div, ← zsmul_eq_mul, ← k c m, g1 c m, map_mul, eq_intCast, mul_div_cancel_left₀ _ d]; simp
  obtain ⟨c', m', o⟩ : ∃ c ∈ S, Odd (g c) := by_contra fun q => by
    simpa [g2] using Finset.dvd_gcd (s := S) (f := g) fun c m => (Int.not_odd_iff_even.1 fun o => q ⟨c, m, o⟩).two_dvd
  exact ⟨.mk' (fun c => ((N / (S.gcd z : ℤ) * φ c : ℚ) : ℂ)) fun _ _ => by simp [mul_add], fun c y p q => ⟨_, v c ((s c).2 ⟨y, p, q⟩)⟩,
    c', ((s c').1 m').imp fun y p => ⟨p.1, p.2, _, o, v c' m'⟩⟩
variable [FiniteDimensional ℂ 𝔲] [IsKilling ℂ 𝔲] [IsSimple ℂ 𝔤] {f : 𝔲 →ₗ⁅ℂ⁆ 𝔤} (w379032 : Function.Injective f) (D : w007618 𝔥 𝓜) (r : w682062 𝔥)
  {σ : 𝔤 →ₗ⁅ℂ⁆ 𝔤} (s0 : ∀ y, σ (σ y) = y) (s1 : ∀ u, σ (f u) = f u) (s2 : ∀ y, σ y = y → ∃ u, ∀ w, ⁅y - f u, f w⁆ = 0)
  (m : x ∈ 𝔥) (n : x ≠ 0)
include w379032 D r s0 s1 s2 m n
omit [FiniteDimensional ℂ 𝔲] in
theorem w511109 (h : ∀ x ∈ 𝔥, ⁅f x, a⁆ = 0) (e : σ a = -a) : killingForm ℂ 𝔤 a a = 0 := by_contra fun q => by
  obtain ⟨φ, p, c, y, w223984, w253539, k, o, q⟩ := w344779 q
  obtain ⟨τ, t0, t⟩ := w236211 φ p
  have t1 : ∀ y, ⁅a, y⁆ = 0 → τ y = y := fun y e => by simpa using t 0 0 (by simp) y ((End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simpa⟩)
  have t2 : ∀ x ∈ 𝔥, τ (f x) = f x := fun x m => t1 _ (by rw [← lie_skew, h x m, neg_zero])
  have w823203 : ∀ y, τ (σ y) = σ (τ y) := w320271 a (f := τ.toLinearMap ∘ₗ σ.toLinearMap) (g := σ.toLinearMap ∘ₗ τ.toLinearMap)
    fun c y m n => by
    obtain ⟨k, q⟩ := p c y m n
    suffices σ y ∈ 𝕎 (-c) by simp [t c k q y m, t (-c) (-k) (by simp [q]) _ this, ← inv_zpow, inv_neg]
    refine (End.mem_maxGenEigenspace _ _ _).2 (((End.mem_maxGenEigenspace _ _ _).1 m).imp fun j => ?_)
    clear m n
    induction j generalizing y with
    | zero => exact fun z => (congrArg σ z).trans (map_zero σ)
    | succ j ih =>
      intro z
      have := ih _ z
      rwa [show σ ((toEnd ℂ 𝔤 𝔤 a - c • 1) y) = -(toEnd ℂ 𝔤 𝔤 a - -c • 1) (σ y) by simp [e]; abel, map_neg, neg_eq_zero] at this
  have w748634 : ∀ u, τ (f u) = f u := by
    have k : ∀ u, ∃ u', f u' = τ (f u) := fun u => (LieSubmodule.lieSpan_le (N := ⟨f.range.toSubmodule.comap (τ.comp f).toLinearMap,
      fun {y u} ⟨u', k⟩ => (s2 (τ (f y)) (by rw [← w823203, s1])).elim fun y' l => ⟨⁅y', u'⁆, (f.map_lie _ _).trans ((sub_eq_zero.1
        ((sub_lie _ _ _).symm.trans (l u'))).symm.trans ((congrArg _ k).trans ((τ.comp f).map_lie y u).symm))⟩⟩)).2
      (fun μ m => ⟨μ, (t2 μ (D.mem m)).symm⟩) (D.gen.ge trivial)
    exact fun u => (k u).elim fun u' l => l.symm.trans (congrArg f (r.rel (R := fun u u' => f u' = τ (f u))
      (fun c x y x' y' a b => by simp [a, b]) k (fun y e => w379032 (by simpa using e)) (fun x m => (t2 x m).symm) l))
  have z0 : ∀ y : 𝔤, y = -y → y = 0 := fun y e =>
    (smul_eq_zero.1 ((two_smul ℂ y).trans (eq_neg_iff_add_eq_zero.1 e))).resolve_left two_ne_zero
  have w874698 : ∀ y, τ y = -y → σ y = y → ∀ w, ⁅f w, y⁆ = 0 := fun y a b w => by
    obtain ⟨u, k⟩ := s2 y b
    have := congrArg τ (k w)
    rw [τ.map_lie, map_sub, w748634, w748634, a, map_zero, ← k w, sub_lie, sub_lie, sub_left_inj, neg_lie] at this
    rw [← lie_skew, z0 _ this.symm, neg_zero]
  obtain b | b := IsSimple.eq_bot_or_eq_top (⟨⨅ y ∈ {y | τ y = -y}, LinearMap.ker (LieAlgebra.ad ℂ 𝔤 y), fun {z w} k => by
    simp only [Submodule.carrier_eq_coe, SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker, ad_apply, Set.mem_setOf_eq] at k ⊢
    intro y l
    have a1 := k ⁅y, z + τ z⁆ (by simp [l, t0])
    have a2 := congrArg (⁅y, ·⁆) (k (z - τ z) (by simp [t0]))
    rw [lie_lie, k y l] at a1
    simp only [add_lie, sub_lie, lie_add, lie_sub, lie_zero, sub_zero, sub_eq_zero] at a1 a2
    exact z0 _ (eq_neg_of_add_eq_zero_left (by rwa [← a2] at a1))⟩ : LieIdeal ℂ 𝔤)
  · refine n ((map_eq_zero_iff f w379032).1 (b.le ((Submodule.mem_iInf _).2 fun y => (Submodule.mem_iInf _).2 fun l : τ y = -y => ?_)))
    have a1 := w874698 (y + σ y) (by simp [w823203, l, add_comm]) (by simp [s0, add_comm]) x
    have g : τ (y - σ y) = -(y - σ y) := by simp [w823203, l]; abel
    have a2 := t1 ⁅f x, y - σ y⁆ (by
      rw [leibniz_lie, ← lie_skew a, h x m, w874698 ⁅a, y - σ y⁆ (by rw [τ.map_lie, t1 a (lie_self a), g, lie_neg])
        (by rw [σ.map_lie, e, map_sub, s0, neg_lie, ← lie_neg, neg_sub])]; simp)
    rw [τ.map_lie, w748634, g, lie_neg] at a2
    have a3 := z0 _ a2.symm
    rw [lie_sub, sub_eq_zero] at a3
    rw [lie_add, ← a3] at a1
    rw [LinearMap.mem_ker, ad_apply, ← lie_skew, z0 _ (eq_neg_of_add_eq_zero_left a1), neg_zero]
  · exact w253539 (w684624 fun w => (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (b.ge (LieSubmodule.mem_top w)) y)
      (show τ y = -y by rw [t c k q y w223984, o.neg_one_zpow, neg_one_smul]))
theorem sym [IsKilling ℂ 𝔥] (h : ∀ x ∈ 𝔥, ⁅f x, a⁆ = 0) (w : 𝔲) : ⁅f w, a⁆ = 0 := by
  have k : ∀ a, (∀ x ∈ 𝔥, ⁅f x, a⁆ = 0) → (∀ x ∈ 𝔥, ⁅f x, a - σ a⁆ = 0) ∧ σ (a - σ a) = -(a - σ a) := fun a h =>
    ⟨fun x m => by rw [lie_sub, h x m, ← s1, ← σ.map_lie, h x m]; simp, by simp [s0]⟩
  have l := fun a => w511109 (a := a) w379032 D r s0 s1 s2 m n
  obtain ⟨w747348, w583709⟩ := k a h
  have e : a - σ a = 0 := (IsKilling.ker_killingForm_eq_bot ℂ 𝔤).le (LinearMap.ext fun y => by
    generalize a - σ a = b at *
    obtain ⟨z, w617143, w020316⟩ := W.w011594 ((LieAlgebra.ad ℂ 𝔤).comp (f.comp 𝔥.incl)) (Q := LinearMap.ker (killingForm ℂ 𝔤 b)) le_top (fun x w _ =>
      (traceForm_apply_lie_apply ℂ 𝔤 𝔤 b (f x) w).symm.trans (by rw [← lie_skew, w747348 x x.2]; simp)) (Submodule.mem_top (x := y))
    obtain ⟨c1, c2⟩ := k z fun x m => w617143 ⟨x, m⟩
    have p := l (b + (z - σ z)) (fun x m => by rw [lie_add, w747348 x m, c1 x m, add_zero]) (by rw [map_add, w583709, c2, neg_add])
    have q := killingForm_of_equiv_apply (LieEquiv.ofBijective σ (Function.Involutive.bijective s0)) b z
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, l b w747348 w583709, l _ c1 c2, traceForm_comm _ _ _ _ b, map_sub] at p
    change killingForm ℂ 𝔤 (σ b) (σ z) = _ at q
    rw [w583709, map_neg, LinearMap.neg_apply] at q
    rw [LinearMap.mem_ker, map_sub] at w020316
    change _ = 0
    linear_combination w020316 + p / 4 - q / 2)
  obtain ⟨u, o⟩ := s2 a (sub_eq_zero.1 e).symm
  rw [w105234 (x := u) D fun y k => (map_eq_zero_iff f w379032).1 (by
    have := o y
    rwa [sub_lie, ← lie_skew a, h y k, neg_zero, zero_sub, neg_eq_zero, ← f.map_lie] at this), map_zero, sub_zero] at o
  rw [← lie_skew, o, neg_zero]

end w581521.w260135.X

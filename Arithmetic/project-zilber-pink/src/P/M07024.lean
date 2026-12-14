import P.M10039

set_option autoImplicit false
noncomputable section
namespace w581521.w030224
open MvPolynomial
open scoped Classical
variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime]

theorem w077265 [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k] {B : Type} [Ring B] [Algebra k B] [Module.Finite k B] {T : B}
    (u : IsUnit T) : ∃ N, 0 < N ∧ T ^ N = 1 := by
  let _ := Algebra.compHom B (algebraMap (ZMod p) k)
  have := IsScalarTower.of_algebraMap_eq' (R := ZMod p) (S := k) (A := B) rfl
  have := Module.Finite.iff_fg.2 (isIntegral_trans (R := ZMod p) T (IsIntegral.of_finite k T)).fg_adjoin_singleton
  obtain ⟨a, b, l, e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => T ^ n)
    (t := Subalgebra.toSubmodule (Algebra.adjoin (ZMod p) {T})) (fun n => pow_mem (Algebra.self_mem_adjoin_singleton _ T) n)
    (Module.finite_of_finite (ZMod p))
  exact ⟨b - a, Nat.sub_pos_of_lt l, (u.pow a).mul_left_cancel (by rw [← pow_add, Nat.add_sub_cancel' l.le, mul_one]; exact e.symm)⟩
variable (p) in
theorem w976892 [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k] {W : Type} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (T : Module.End k W) (h : ∀ x, T x = 0 → x = 0) : ∃ N, 0 < N ∧ T ^ N = 1 :=
  w077265 (p := p) (k := k) ((LinearMap.isUnit_iff_ker_eq_bot T).2 (LinearMap.ker_eq_bot'.2 h))
theorem w358874 {R N N' : Type} [CommRing R] [IsNoetherianRing R] [CommRing N] [CommRing N'] (f : R →+* N) (g : N →+* N')
    (i : Function.Injective g) (h : (g.comp f).Finite) : f.Finite := by
  algebraize [f, g.comp f]
  exact .of_injective (AlgHom.mk g fun _ => rfl : N →ₐ[R] N').toLinearMap i
variable (k p) in
theorem w562669 [CharP k p] [PerfectRing k p] (A F : Type) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] [Field F]
    [Algebra A F] [IsFractionRing A F] : Module.Finite A (integralClosure A F) := by
  obtain ⟨s, g, inj, fin⟩ := exists_finite_inj_algHom_of_fg k A
  let P := MvPolynomial (Fin s) k
  let _ := g.toRingHom.toAlgebra
  have : Module.Finite P A := fin
  let _ := ((algebraMap A F).comp g.toRingHom).toAlgebra
  have := IsScalarTower.of_algebraMap_eq' (R := P) (S := A) (A := F) rfl
  have := (faithfulSMul_iff_algebraMap_injective P A).2 inj
  have := (faithfulSMul_iff_algebraMap_injective P F).2 ((IsFractionRing.injective A F).comp inj)
  let _ := FractionRing.liftAlgebra P F
  have := w581521.v974137.T.w134195 P A (FractionRing P) F
  let S := separableClosure (FractionRing P) F
  have := IsIntegralClosure.finite P (FractionRing P) S (integralClosure P S)
  have := expChar_of_injective_algebraMap (FaithfulSMul.algebraMap_injective P F) p
  have := (algebraMap S F).expChar (algebraMap S F).injective p
  obtain ⟨e, q⟩ : ∃ e, ∀ x : F, x ^ p ^ e ∈ S := ⟨_, fun x => (IsPurelyInseparable.exponent_def' S p x).elim fun y r =>
    r ▸ show algebraMap S F y ∈ S from y.2⟩
  refine RingHom.finite_algebraMap.1 (.of_comp_finite (f := algebraMap P A) (w358874 _ (RingHom.codRestrict
    ((((iterateFrobenius F p e).codRestrict S q)).comp (integralClosure A F).val.toRingHom) (integralClosure P S) fun x =>
      (isIntegral_algHom_iff (S.val.restrictScalars P) Subtype.val_injective).1 ((isIntegral_trans (R := P) x.1 x.2).pow _))
    (fun x y r => Subtype.ext (iterateFrobenius_inj F p e (congrArg (·.1.1) r))) ?_))
  convert (RingHom.finite_algebraMap.2 ‹Module.Finite P (integralClosure P S)›).comp (RingHom.IsIntegral.to_finite
    (f := iterateFrobenius P p e) (fun x => ⟨_, Polynomial.monic_X_pow_sub_C x (pow_ne_zero e (Fact.out : p.Prime).ne_zero), by
      simp [iterateFrobenius_def]⟩) (.of_comp_finiteType (f := algebraMap k P) ((algebraMap k P).iterateFrobenius_comm p e ▸
        (RingHom.finiteType_algebraMap.2 inferInstance).comp (.of_surjective _ (bijective_iterateFrobenius k p e).2))))
  exact RingHom.ext fun x => Subtype.ext (Subtype.ext (map_pow (algebraMap P F) x _).symm)

variable (k p) in
theorem w293358 [CharP k p] [PerfectRing k p] {C : Type} [CommRing C] [Algebra k C] [Algebra.FiniteType k C] (P : Ideal C) (h : P.IsPrime) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra C F), (∀ a, algebraMap C F a = 0 ↔ a ∈ P) ∧ Module.Finite C (integralClosure C F) := by
  have := Algebra.FiniteType.isNoetherianRing k C
  have := w562669 k p (C ⧸ P) (FractionRing (C ⧸ P))
  have := Module.Finite.trans (R := C) (C ⧸ P) (integralClosure (C ⧸ P) (FractionRing (C ⧸ P)))
  exact ⟨FractionRing (C ⧸ P), _, _, fun a => (map_eq_zero_iff (algebraMap (C ⧸ P) _) (IsFractionRing.injective _ _)).trans
    Ideal.Quotient.eq_zero_iff_mem, .of_injective
      (⟨⟨fun x => ⟨x.1, IsIntegral.tower_top x.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩ :
        integralClosure C (FractionRing (C ⧸ P)) →ₗ[C] integralClosure (C ⧸ P) (FractionRing (C ⧸ P))) fun _ _ e =>
          Subtype.ext (congrArg (fun z : integralClosure (C ⧸ P) (FractionRing (C ⧸ P)) => z.1) e)⟩

section
variable {𝒢 : Type} (C : Subalgebra k (𝒢 → k))
def w682062 : Subalgebra C (𝒢 → k) where
  carrier := {f | ∀ g, ∃ e ∈ C, e g ≠ 0 ∧ e * f ∈ C}
  mul_mem' a b g := (a g).elim fun e q => (b g).elim fun e' q' => ⟨e * e', mul_mem q.1 q'.1, mul_ne_zero q.2.1 q'.2.1,
    mul_mul_mul_comm e _ e' _ ▸ mul_mem q.2.2 q'.2.2⟩
  add_mem' a b g := (a g).elim fun e q => (b g).elim fun e' q' => ⟨e * e', mul_mem q.1 q'.1, mul_ne_zero q.2.1 q'.2.1, by
    rw [mul_add, mul_right_comm, mul_assoc e e']; exact add_mem (mul_mem q.2.2 q'.1) (mul_mem q.1 q'.2.2)⟩
  algebraMap_mem' c _ := ⟨1, one_mem C, one_ne_zero, mul_mem (one_mem C) c.2⟩
theorem w942955 {S : Subalgebra C (𝒢 → k)} (l : S ≤ w682062 C) {F : Type} [Field F] [Algebra C F] {P : Ideal C}
    (z : ∀ a, algebraMap C F a = 0 ↔ a ∈ P) {g : 𝒢} (h : ∀ a ∈ P, a.1 g = 0) :
    ∃ w : S →ₐ[C] F, ∀ f (e a : C), w f = 0 → e.1 * f.1 = a.1 → a ∈ P := by
  choose e a b c using fun f : S => show ∃ e a : C, algebraMap C F e ≠ 0 ∧ e.1 * f.1 = a.1 from (l f.2 g).elim fun e q =>
    ⟨⟨e, q.1⟩, ⟨_, q.2.2⟩, fun o => q.2.1 (h _ ((z _).1 o)), rfl⟩
  have k : ∀ (f : S) (e' a' : C), e'.1 * f.1 = a'.1 → algebraMap C F e' * (algebraMap C F (a f) / algebraMap C F (e f)) =
      algebraMap C F a' := fun f e' a' q => by
    rw [← mul_div_assoc, div_eq_iff (b f), ← map_mul, ← map_mul]
    exact congrArg _ (Subtype.ext (show e'.1 * (a f).1 = a'.1 * (e f).1 by rw [← c, ← q]; ring))
  have w456038 := fun r : C => (one_mul _).symm.trans ((congrArg (· * _) (map_one _).symm).trans (k (algebraMap C S r) 1 r (one_mul _)))
  refine ⟨⟨RingHom.mk' ⟨⟨fun f => algebraMap C F (a f) / algebraMap C F (e f), (w456038 1).trans (map_one _)⟩, fun f f' => ?_⟩
    fun f f' => ?_, w456038⟩, fun f e' a' o q => (z _).1 ((k f e' a' q).symm.trans (mul_eq_zero_of_right _ o))⟩
  · have := k (f * f') (e f * e f') (a f * a f') (show (e f).1 * (e f').1 * (f.1 * f'.1) = (a f).1 * (a f').1 by rw [← c, ← c]; ring)
    rw [map_mul, map_mul] at this
    exact (eq_div_of_mul_eq (mul_ne_zero (b f) (b f')) ((mul_comm _ _).trans this)).trans (mul_div_mul_comm _ _ _ _)
  · have := k (f + f') (e f * e f') (a f * e f' + e f * a f')
      (show (e f).1 * (e f').1 * (f.1 + f'.1) = (a f).1 * (e f').1 + (e f).1 * (a f').1 by rw [← c, ← c]; ring)
    rw [map_mul, map_add, map_mul, map_mul] at this
    exact (eq_div_of_mul_eq (mul_ne_zero (b f) (b f')) ((mul_comm _ _).trans this)).trans (div_add_div _ _ (b f) (b f')).symm
variable (p) in
theorem w359148 [CharP k p] [PerfectRing k p] [Algebra.FiniteType k C] : Module.Finite C ↥(w682062 C ⊓ integralClosure C (𝒢 → k)) := by
  have := Algebra.FiniteType.isNoetherianRing k C
  let J := {P : Ideal C | P ∈ minimalPrimes C ∧ ∃ g, ∀ a ∈ P, a.1 g = 0}
  have : Finite J := ((minimalPrimes.finite_of_isNoetherianRing C).subset fun _ h => h.1).to_subtype
  choose F _ _ z w379032 using fun P : J => w293358 k p P.1 P.2.1.1.1
  choose w hw using fun P : J => w942955 C (S := w682062 C ⊓ integralClosure C (𝒢 → k)) inf_le_left (z P) P.2.2.choose_spec
  refine .of_injective (LinearMap.pi fun P : J => ((w P).codRestrict (integralClosure C (F P))
    fun f => ((isIntegral_algHom_iff (Subalgebra.val _) Subtype.val_injective).1 f.2.2).map (w P)).toLinearMap)
    ((injective_iff_map_eq_zero _).2 fun f h => Subtype.ext (funext fun g => ?_))
  have := RingHom.ker_isPrime ((Pi.evalRingHom _ g).comp C.val.toRingHom)
  obtain ⟨P, a, b⟩ := Ideal.exists_minimalPrimes_le (bot_le (a := RingHom.ker ((Pi.evalRingHom _ g).comp C.val.toRingHom)))
  obtain ⟨e, c, d, q⟩ := f.2.1 g
  exact (mul_eq_zero.1 (b (hw ⟨P, a, g, b⟩ f ⟨e, c⟩ ⟨_, q⟩ (congrArg Subtype.val (congrFun h _)) rfl))).resolve_left d
end

theorem w590779 [IsAlgClosed k] [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k] {ι 𝒢 : Type} [Finite ι] {u u' : 𝒢 → ι → k}
    {C : Subalgebra k (𝒢 → k)} (hC : C = Algebra.adjoin k (.range fun i g => u' g i)) (w510753 : Set.range u = Set.range u')
    (sc : ∀ t : k, t ≠ 0 → ∀ g, ∃ g', u g' = t • u g ∧ u' g' = t • u' g) (int : ∀ i, IsIntegral C (u · i))
    (inv : ∀ g, ∃ g₀, ∃ t : k, t ≠ 0 ∧ u' g₀ = t • u' g ∧ ∀ i, ∃ e ∈ C, e g₀ ≠ 0 ∧ e * (u · i) ∈ C) :
    ∃ N, 0 < N ∧ ∀ g : ℕ → 𝒢, (∀ j, u (g (j + 1)) = u' (g j)) → u (g N) = u (g 0) := by
  have := charP_of_injective_algebraMap (algebraMap (ZMod p) k).injective p
  have w922812 : ∀ c, c ∈ C ↔ ∃ P : MvPolynomial ι k, ∀ g, c g = aeval (u' g) P := fun c => by
    rw [hC, Algebra.adjoin_range_eq_range_aeval]
    exact exists_congr fun P => eq_comm.trans (funext_iff.trans (forall_congr' fun g =>
      Eq.congr_right (comp_aeval_apply (fun i g => u' g i) (Pi.evalAlgHom k (fun _ => k) g) P)))
  have : Algebra.FiniteType k C := hC ▸ Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  have := Algebra.FiniteType.isNoetherianRing k C
  have w036286 : ∀ i, (u · i) ∈ w682062 C := fun i g => by
    obtain ⟨g₀, t, t0, q, h⟩ := inv g
    obtain ⟨e, a, b, c⟩ := h i
    obtain ⟨P, a⟩ := (w922812 _).1 a
    obtain ⟨Q, c⟩ := (w922812 _).1 c
    have v : ∀ (P : MvPolynomial ι k) g, aeval (u' g) (aeval (fun i => t • (X i : MvPolynomial ι k)) P) = aeval (t • u' g) P := fun P g =>
      (comp_aeval_apply (fun i => t • (X i : MvPolynomial ι k)) (aeval (u' g)) P).trans (congrArg (aeval · P) (funext fun i => by simp))
    refine ⟨fun g => aeval (t • u' g) P, (w922812 _).2 ⟨_, fun g => (v P g).symm⟩, by rwa [a, q] at b,
      (w922812 _).2 ⟨t⁻¹ • aeval (fun i => t • X i) Q, fun g => ?_⟩⟩
    obtain ⟨g', x, y⟩ := sc t t0 g
    rw [map_smul, v, ← y, ← c, Pi.mul_apply, Pi.mul_apply, a, x, y, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm,
      inv_mul_cancel_left₀ t0]
  have dp : ∀ f ∈ w682062 C, ∀ g g', u' g = u' g' → f g = f g' := fun f h g g' q => by
    obtain ⟨e, a, b, c⟩ := h g
    obtain ⟨P, a⟩ := (w922812 _).1 a
    obtain ⟨Q, c⟩ := (w922812 _).1 c
    exact mul_left_cancel₀ b ((c g).trans (by rw [a, q, ← a, ← c]; rfl))
  have du : ∀ g g', u' g = u' g' → u g = u g' := fun g g' q => funext fun i => dp _ (w036286 i) g g' q
  choose κ hκ using fun g => w510753.le ⟨g, rfl⟩
  let T : (𝒢 → k) →ₐ[k] 𝒢 → k := Pi.algHom k _ fun g => Pi.evalAlgHom k _ (κ g)
  let R := w682062 C ⊓ integralClosure C (𝒢 → k)
  have w525304 : C ≤ (R.restrictScalars k).comap T := hC.le.trans (Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    exact Set.mem_of_eq_of_mem (s := R) (funext fun g => congrFun (hκ g) i) (Algebra.mem_inf.2 ⟨w036286 i, int i⟩)))
  let W : Submodule k (𝒢 → k) :=
    { carrier := {f | f ∈ R ∧ ∀ t ≠ 0, ∀ g g', u' g' = t • u' g → f g' = t * f g}
      zero_mem' := ⟨zero_mem R, fun _ _ _ _ _ => (mul_zero _).symm⟩
      add_mem' := fun a b => ⟨add_mem a.1 b.1, fun t z g g' q => (congrArg₂ (· + ·) (a.2 t z g g' q) (b.2 t z g g' q)).trans (mul_add _ _ _).symm⟩
      smul_mem' := fun c f a => ⟨(R.restrictScalars k).smul_mem a.1 c, fun t z g g' q =>
        (congrArg (c * ·) (a.2 t z g g' q)).trans (mul_left_comm _ _ _)⟩ }
  have w731930 : ∀ f ∈ W, T.toLinearMap f ∈ W := fun f h => ⟨⟨fun g => by
      obtain ⟨e, a, b, c⟩ := h.1.1 (κ g)
      obtain ⟨e₁, a₁, b₁, c₁⟩ := (w525304 a).1 g
      obtain ⟨e₂, a₂, b₂, c₂⟩ := (w525304 c).1 g
      exact ⟨e₁ * T e * e₂, mul_mem c₁ a₂, mul_ne_zero (mul_ne_zero b₁ b) b₂, Set.mem_of_eq_of_mem (s := C)
        (show e₁ * T e * e₂ * T f = e₁ * (e₂ * T (e * f)) by rw [map_mul]; ring) (mul_mem a₁ c₂)⟩,
      isIntegral_trans (A := integralClosure C (𝒢 → k)) _ (IsIntegral.map_of_comp_eq ((T.toRingHom.comp C.val.toRingHom).codRestrict _
        fun c => (w525304 c.2).2) T.toRingHom rfl h.1.2)⟩, fun t z g g' q => h.2 t z _ _ ((sc t z g).elim fun g₁ x => by
      rw [hκ, hκ, ← x.1, du _ _ (q.trans x.2.symm)])⟩
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := C) (W : Set (𝒢 → k))).1
    ((Module.Finite.iff_fg (N := Subalgebra.toSubmodule R)).1 (w359148 p C) |>.of_le (Submodule.span_le.2 fun _ h => h.1))
  have : FiniteDimensional k W := Submodule.finiteDimensional_of_le (S₂ := Submodule.span k (s : Set (𝒢 → k))) fun f h => by
    obtain ⟨c, -, e⟩ := Submodule.mem_span_finset.1 (s2.le (Submodule.subset_span h))
    choose P q using fun b => (w922812 _).1 (c b).2
    refine Set.mem_of_eq_of_mem (funext fun g => ?_) (sum_mem fun b (m : b ∈ s) =>
      Submodule.smul_mem _ (aeval (0 : ι → k) (P b)) (Submodule.subset_span m))
    have v : ∀ t, Polynomial.aeval t (∑ b ∈ s, b g • aeval (fun i => u' g i • (Polynomial.X : Polynomial k)) (P b) - Polynomial.C (f g)) =
        ∑ b ∈ s, aeval (t • u' g) (P b) * b g - f g := fun t => by
      rw [map_sub, map_sum, Polynomial.aeval_C]
      exact congrArg (· - _) (Finset.sum_congr rfl fun b _ => by
        rw [map_smul, comp_aeval_apply, smul_eq_mul, mul_comm]
        exact congrArg (aeval · (P b) * _) (funext fun i => by simp [mul_comm]))
    have := v 0
    rw [Polynomial.eq_zero_of_infinite_isRoot _ ((Set.finite_singleton (0 : k)).infinite_compl.mono fun t z =>
      (congrFun (Polynomial.coe_aeval_eq_eval t) _).symm.trans ((v t).trans (sub_eq_zero.2 (mul_left_cancel₀ z (by
        obtain ⟨g', -, y⟩ := sc t z g
        rw [← h.2 t z g g' y, ← e, Finset.sum_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b m => by rw [mul_left_comm, ← (s1 m).2 t z g g' y, ← y, ← q]; rfl))))),
      map_zero, zero_smul, eq_comm, sub_eq_zero] at this
    rw [← this, Finset.sum_apply]
    rfl
  obtain ⟨N, n0, e⟩ := w976892 p (T.toLinearMap.restrict w731930)
    ((fun f h => Subtype.ext (funext fun g => (w510753.ge ⟨g, rfl⟩).elim fun g₁ x =>
      (dp _ f.2.1.1 _ _ (x.symm.trans (hκ g₁).symm)).trans (congrFun (congrArg Subtype.val h) g₁))))
  refine ⟨N, n0, fun g h => du _ _ (funext fun i => ?_)⟩
  have v : ∀ (n : ℕ) (f : W), ((T.toLinearMap.restrict w731930 ^ n) f).1 (g n) = f.1 (g 0) := fun n f => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ']; exact (dp _ ((T.toLinearMap.restrict w731930 ^ n) f).2.1.1 _ _ ((hκ _).trans (h n))).trans ih
  have := v N ⟨(u' · i), R.algebraMap_mem ⟨_, (w922812 _).2 ⟨X i, fun _ => (aeval_X _ i).symm⟩⟩, fun t _ g g' q => congrFun q i⟩
  rwa [e] at this

end w581521.w030224

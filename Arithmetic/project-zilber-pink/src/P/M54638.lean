import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w101995
open Module Polynomial

variable {P B V K R R' A S : Type} [CommRing P] [CommRing B] [CommRing V] [CommRing R] [CommRing R'] [CommRing A] [CommRing S]
section
variable [Field K] [IsAlgClosed K]
theorem ext (e : B →+* R) (he : e.IsIntegral) (ψ : B →+* K) (k : ∀ b, e b = 0 → ψ b = 0) : ∃ χ : R →+* K, ∀ b, χ (e b) = ψ b := by
  let _ := e.toAlgebra
  have : Algebra.IsIntegral B R := ⟨he⟩
  have := RingHom.ker_isPrime ψ
  obtain ⟨Q, -, hQ, c⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker ψ) (⊥ : Ideal R) k
  let _ : Algebra (B ⧸ Q.comap (algebraMap B R)) K := (Ideal.Quotient.lift _ ψ fun a ha => c.le ha).toAlgebra
  have : IsTorsionFree (B ⧸ Q.comap (algebraMap B R)) K := isTorsionFree_iff_algebraMap_injective.2
    ((Ideal.injective_lift_iff _).2 c.symm)
  have : IsTorsionFree (B ⧸ Q.comap (algebraMap B R)) (R ⧸ Q) := isTorsionFree_iff_algebraMap_injective.2
    Ideal.algebraMap_quotient_injective
  exact ⟨(IsAlgClosed.lift : (R ⧸ Q) →ₐ[B ⧸ Q.comap (algebraMap B R)] K).toRingHom.comp (Ideal.Quotient.mk Q),
    fun b => (IsAlgClosed.lift : (R ⧸ Q) →ₐ[B ⧸ Q.comap (algebraMap B R)] K).commutes (Ideal.Quotient.mk _ b)⟩
end
theorem w110703 {B₀ : Subring B} (fin : B₀.subtype.Finite) (β : B →+* A) (S₀ : Subring A) (h : ∀ b ∈ B₀, β b ∈ S₀) (b : B) :
    IsIntegral S₀ (β b) := by
  obtain ⟨q, m, z⟩ := fin.to_isIntegral b
  refine ⟨q.map (β.restrict B₀ S₀ h), m.map _, ?_⟩
  rw [eval₂_map]
  exact (hom_eval₂ q B₀.subtype β b).symm.trans (by rw [z, map_zero])
theorem lo [Field K] [IsAlgClosed K] {T : Type} {B₀ : Subring B} (fin : B₀.subtype.Finite) (ev : T → P →+* V) (z : T → B →+* V)
    (χ : P →+* K) (h : ∀ f, (∀ t, ev t f = 0) → χ f = 0) (h₀ : B₀ ≤ (RingHom.pi ev).range.comap (RingHom.pi z)) :
    ∃ w : B →+* K, ∀ (κ : Type) [Fintype κ] (b : κ → B) (g : κ → P) f, (∀ t, ∑ l, z t (b l) * ev t (g l) = ev t f) →
      ∑ l, w (b l) * χ (g l) = χ f := by
  obtain ⟨χ', k⟩ := ext ((algebraMap _ (integralClosure (RingHom.pi ev).range (T → V))).comp (RingHom.pi ev).rangeRestrict)
    (.trans _ _ (RingHom.isIntegral_of_surjective _ (RingHom.rangeRestrict_surjective _)) Algebra.IsIntegral.isIntegral) χ fun f u =>
    h f fun t => congrFun (congrArg Subtype.val u) t
  refine ⟨χ'.comp ((RingHom.pi z).codRestrict _ (w110703 fin _ _ h₀)), fun κ _ b g f u => ?_⟩
  refine (Finset.sum_congr rfl fun l _ => (congrArg _ (k (g l)).symm).trans (χ'.map_mul _ _).symm).trans ((map_sum χ' _ _).symm.trans
    ((congrArg χ' (Subtype.ext (funext fun t => Eq.trans ?_ (u t)))).trans (k f)))
  rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply]
  rfl
theorem v485645 {K K' : Type} [Field K] [Field K'] (f : K →+* K') (O : ValuationSubring K) :
    ∃ O' : ValuationSubring K', ∀ x, f x ∈ O' ↔ x ∈ O := by
  obtain ⟨O', h, l⟩ := IsLocalRing.exists_factor_valuationRing (f.comp O.subtype)
  refine ⟨O', fun x => ⟨fun u => by_contra fun n => ?_, fun u => h ⟨x, u⟩⟩⟩
  have i := (O.mem_or_inv_mem x).resolve_left n
  have x0 : x ≠ 0 := fun z => n (z ▸ O.zero_mem)
  obtain ⟨y, e⟩ := (l.map_nonunit ⟨_, i⟩ (IsUnit.of_mul_eq_one ⟨f x, u⟩ (Subtype.ext (by
    show f x⁻¹ * f x = 1
    rw [← map_mul, inv_mul_cancel₀ x0, map_one])))).exists_right_inv
  have : x = y := by
    have := congrArg Subtype.val e
    exact (inv_mul_eq_one₀ x0).1 this
  exact n (this ▸ y.2)
theorem w421428 {K K' : Type} [Field K] [Field K'] (f : K →+* K') (x : R →+* K) {u : K} {v : K'} (h : IsAlgebraic (f.comp x).range v)
    {a b : R} (a0 : x a ≠ 0) (e : f (x a * u) = f (x b) * v) : IsAlgebraic x.range u := by
  let g : x.range ≃+* (f.comp x).range := (x.range.equivMapOfInjective f f.injective).trans (RingEquiv.subringCongr (RingHom.map_range f x))
  have : IsAlgebraic (f.comp x).range (f (x a * u)) := e ▸ (isAlgebraic_algebraMap (⟨_, b, rfl⟩ : (f.comp x).range)).mul h
  have k : IsAlgebraic x.range (x a * u) := this.of_ringHom_of_comp_eq g.toRingHom f g.surjective f.injective rfl
  exact .of_mul (mem_nonZeroDivisors_of_ne_zero a0) (isAlgebraic_algebraMap (⟨_, a, rfl⟩ : x.range)) k
theorem w443008 [IsDomain A] (τ : A →+* A) (i : Function.Injective τ) {q : A[X]} (q0 : q ≠ 0) (h : q.map τ = q) {u : A} (z : q.eval u = 0) :
    ∃ n, 0 < n ∧ (τ ^ n) u = u := by
  have r : ∀ n, q.IsRoot (τ^[n] u) := fun n => by
    induction n with
    | zero => exact z
    | succ n k => rw [Function.iterate_succ_apply', ← h]; exact k.map
  obtain ⟨a, b, l, e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n => τ^[n] u) r (finite_setOfPred_isRoot q0)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt l
  refine ⟨c + 1, c.succ_pos, i.iterate a ?_⟩
  rw [RingHom.coe_pow, ← Function.iterate_add_apply, ← add_assoc]
  exact e.symm
open TrivSqZeroExt in
def v757872 (s : S →+* A) (c : A) (d : Derivation ℤ S S) : S →+* TrivSqZeroExt A A where
  toFun g := inl (s g) + inr (c * s (d g))
  map_one' := by simp
  map_zero' := by simp
  map_add' _ _ := by ext <;> simp [mul_add]
  map_mul' _ _ := by ext <;> simp [mul_add]; ring
open MvPowerSeries in
theorem w684590 {σ : Type} [CharZero A] [IsDomain A] (Z : MvPowerSeries σ A → Prop) (h0 : ∀ g, Z g → constantCoeff g = 0)
    (h1 : ∀ g i, Z g → Z (pderiv i g)) {g} (h : Z g) : g = 0 := by
  have : ∀ d e : σ →₀ ℕ, (∀ g, Z g → coeff e g = 0) → ∀ g, Z g → coeff (e + d) g = 0 := fun d => by
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add a b u v => exact fun e k => add_assoc e a b ▸ v _ (u e k)
    | single i n =>
      induction n with
      | zero => simp
      | succ n u =>
        intro e k g z
        have := u e k _ (h1 g i z)
        rw [coeff_pderiv] at this
        rw [Finsupp.single_add, ← add_assoc]
        exact (mul_eq_zero.1 this).resolve_right (Nat.cast_add_one_ne_zero _)
  ext d
  exact zero_add d ▸ this d 0 h0 g h

theorem w150260 (s : S →+* A) (c : A) (d : Derivation ℤ S S) (g) : (v757872 s c d g).fst = s g := by simp [v757872]
theorem w920964 (s : S →+* A) (c : A) (d : Derivation ℤ S S) (g) : (v757872 s c d g).snd = c * s (d g) := by simp [v757872]
theorem v202846 {q : A} (r : IsRegular q) [h : IsHausdorff (Ideal.span {q}) A] [IsDomain (A ⧸ Ideal.span {q})] : IsDomain A := by
  have P := (Ideal.Quotient.isDomain_iff_prime (Ideal.span {q})).1 inferInstance
  have z : ∀ a : A, (∀ n, q ^ n ∣ a) → a = 0 := fun a k => h.haus a fun n => by
    simpa [SModEq.zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using k n
  have k : ∀ a b : A, a * b = 0 → b ≠ 0 → q ∣ a := fun a b e n => by_contra fun u => n (z b fun i => by
    induction i with
    | zero => simp
    | succ i v =>
      obtain ⟨c, rfl⟩ := v
      have : a * c = 0 := (r.pow i).left (by simpa [mul_left_comm] using e)
      exact pow_succ q i ▸ mul_dvd_mul_left _ (Ideal.mem_span_singleton.1 ((P.mem_or_mem (this ▸ zero_mem _)).resolve_left
        (mt Ideal.mem_span_singleton.1 u))))
  have := (Ideal.Quotient.mk (Ideal.span {q})).domain_nontrivial
  have : NoZeroDivisors A := ⟨fun {a b} e => or_iff_not_imp_right.2 fun n => z a fun i => by
    induction i with
    | zero => simp
    | succ i v =>
      obtain ⟨c, rfl⟩ := v
      exact pow_succ q i ▸ mul_dvd_mul_left _ (k c b ((r.pow i).left (by simpa [mul_assoc] using e)) n)⟩
  exact NoZeroDivisors.to_isDomain A
theorem v185148 [IsDomain R] {κ : Type} [Fintype κ] (ι : R →+* B) (b : κ → B) (q r : κ → R) (q0 : ∀ l, q l ≠ 0)
    (h : ∀ l, ∃ P : R[X], P ≠ 0 ∧ P.eval₂ ι (b l) = 0) : ∃ P : R[X], P ≠ 0 ∧ ∀ l (A : Type) [CommRing A] (β : B →+* A) u,
      β (ι (q l)) * u = β (ι (r l)) * β (b l) → P.eval₂ (β.comp ι) u = 0 := by
  choose P n z using h
  refine ⟨∏ l, ((P l).scaleRoots (r l)).comp (C (q l) * X), Finset.prod_ne_zero_iff.2 fun l _ => mt (comp_C_mul_X_eq_zero_iff
    (mem_nonZeroDivisors_of_ne_zero (q0 l))).1 (scaleRoots_ne_zero (n l) _), fun l A _ β u e =>
      eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ l)) ?_⟩
  rw [eval₂_comp, eval₂_mul, eval₂_C, eval₂_X, RingHom.comp_apply, e]
  exact scaleRoots_eval₂_eq_zero (β.comp ι) (by rw [← hom_eval₂, z, map_zero])
theorem w199536 {p : ℕ} (hp : p.Prime) [h : IsHausdorff (Ideal.span {(p : A)}) A] {σ : A →+* A} (b : Function.Bijective σ) {φ : R →+* R}
    (l : ∀ f, φ f - f ^ p ∈ Ideal.span {(p : R)}) {x y : R →+* A} (hx : x.comp φ = σ.comp x) (hy : y.comp φ = σ.comp y)
    (m : ∀ f, (p : A) ∣ x f - y f) : x = y := by
  have k : ∀ i f, (p : A) ^ (i + 1) ∣ x f - y f := fun i => by
    induction i with
    | zero => simpa using m
    | succ i v =>
      intro f
      obtain ⟨g, e⟩ := Ideal.mem_span_singleton.1 (l f)
      have : σ (x f - y f) = (x f ^ p - y f ^ p) + p * (x g - y g) := by
        have e' : φ f = f ^ p + p * g := by rw [← e, add_sub_cancel]
        rw [map_sub, ← σ.comp_apply, ← σ.comp_apply, ← hx, ← hy, x.comp_apply, y.comp_apply, e']
        simp only [map_add, map_mul, map_pow, map_natCast]
        ring
      have d : (p : A) ^ (i + 1 + 1) ∣ σ (x f - y f) := by
        rw [this, pow_succ']
        refine dvd_add ?_ (mul_dvd_mul_left _ (v g))
        rw [← Commute.geom_sum₂_mul (Commute.all _ _)]
        refine mul_dvd_mul ?_ (v f)
        exact (dvd_geom_sum₂_iff_of_dvd_sub (m f)).2 (dvd_mul_right _ _)
      obtain ⟨c, d⟩ := d
      obtain ⟨c, rfl⟩ := b.2 c
      exact ⟨c, b.1 (by simpa using d)⟩
  ext f
  exact sub_eq_zero.1 (h.haus _ fun n => by
    simpa [SModEq.zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using (pow_dvd_pow _ n.le_succ).trans (k n f))
theorem w780393 {κ : Type} [Finite κ] (Q : κ → ℕ → Prop) (h : ∀ l, ∃ n, 0 < n ∧ Q l n) (m : ∀ l a b, Q l a → Q l b → Q l (a + b)) :
    ∃ n, 0 < n ∧ ∀ l, Q l n := by
  have := Fintype.ofFinite κ
  choose n o q using h
  refine ⟨∏ l, n l, Finset.prod_pos fun l _ => o l, fun l => ?_⟩
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ l)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := c) (by
    rintro rfl
    exact (Finset.prod_pos fun l _ => o l).ne' e)
  rw [e]
  clear e
  induction c with
  | zero => simpa using q l
  | succ c v => exact Nat.mul_succ _ _ ▸ m l _ _ v (q l)
theorem w785716 {p m : ℕ} (I : Ideal R) (J : Ideal A) (f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ I) (h : f.Etale) (x : R →+* A) (l : I ≤ J.comap x)
    (σ : A →+* A) (s : J ≤ J.comap σ) (k : ∀ a, ∃ n, 0 < n ∧ (σ ^ n) a - a ∈ J) : ∃ n, 0 < n ∧ ∀ r, (σ ^ n) (x r) - x r ∈ J := by
  have s' : ∀ n, ∀ a ∈ J, (σ ^ n) a ∈ J := fun n => by
    induction n with
    | zero => exact fun _ => id
    | succ n v => exact fun a u => pow_succ σ n ▸ v _ (s u)
  have : Algebra.FiniteType ℤ (R ⧸ I) := by
    have := (RingHom.FiniteType.of_finitePresentation h.finitePresentation).comp
      (RingHom.finiteType_algebraMap.2 ((Algebra.FiniteType.of_surjective (Algebra.ofId ℤ (ZMod p)) (ZMod.ringHom_surjective _)).trans
        (inferInstance : Algebra.FiniteType (ZMod p) (MvPolynomial (Fin m) (ZMod p)))))
    rwa [RingHom.ext_int (f.comp _) (algebraMap ℤ _), RingHom.finiteType_algebraMap] at this
  obtain ⟨t, ht⟩ := this.1
  choose g hg using Ideal.Quotient.mk_surjective (I := I)
  obtain ⟨n, o, q⟩ := w780393 (fun (l : t) n => (σ ^ n) (x (g l)) - x (g l) ∈ J) (fun l => k _) fun l a b u v => by
    simpa [pow_add] using J.add_mem (s' a _ v) u
  refine ⟨n, o, fun r => Ideal.Quotient.eq.1 ?_⟩
  exact DFunLike.congr_fun (AlgHom.ext_of_adjoin_eq_top ht (φ₁ := (Ideal.quotientMap J ((σ ^ n).comp x) fun a u => s' n _ (l u)).toIntAlgHom)
    (φ₂ := (Ideal.quotientMap J x l).toIntAlgHom) fun a u => hg a ▸ Ideal.Quotient.eq.2 (q ⟨a, u⟩)) (Ideal.Quotient.mk I r)
theorem w213143 {K : Type} [Field K] (O : ValuationSubring K) {x : K} (h : IsIntegral O.toSubring x) : x ∈ O :=
  let ⟨y, u⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := K) (x := x)).1 (show IsIntegral O x from h); u ▸ y.2
theorem w032781 [IsDomain A] [Algebra S A] (τ : A →+* A) (i : Function.Injective τ) (j : Function.Injective (algebraMap S A))
    (h : τ.comp (algebraMap S A) = algebraMap S A) {u : A} : IsAlgebraic S u → ∃ n, 0 < n ∧ (τ ^ n) u = u := fun ⟨q, q0, z⟩ =>
  w443008 τ i ((Polynomial.map_ne_zero_iff j).2 q0) (by rw [map_map, h]) (by rwa [eval_map_algebraMap])
theorem w955839 (σ : ℂ →+* ℂ) {p : ℕ} (hp : p.Prime) {b : ℂ} (h : b ∈ Subfield.closure {ζ : ℂ | ∃ j : ℕ, j.Coprime p ∧ ζ ^ j = 1}) :
    ∃ n, 0 < n ∧ (σ ^ n) b = b := w032781 (S := ℚ) σ σ.injective (RingHom.injective _) (Subsingleton.elim _ _)
  (mem_algebraicClosure_iff.1 ((Subfield.closure_le (s := {ζ : ℂ | ∃ j : ℕ, j.Coprime p ∧ ζ ^ j = 1}) (t := (algebraicClosure ℚ ℂ).toSubfield)).2 (fun _ u => u.elim fun j ⟨c, z⟩ =>
    mem_algebraicClosure_iff.2 (.of_pow (n := j) (Nat.pos_of_ne_zero fun e => hp.ne_one (by simpa [e] using c)) (z ▸ isAlgebraic_one))) h))
theorem w536098 {x : R →+* A} {φ : R →+* R} {σ : A →+* A} (h : x.comp φ = σ.comp x) (n : ℕ) : x.comp (φ ^ n) = (σ ^ n).comp x := by
  induction n with
  | zero => rfl
  | succ n k => rw [pow_succ, pow_succ, RingHom.mul_def, RingHom.mul_def, ← RingHom.comp_assoc, k, RingHom.comp_assoc, h, RingHom.comp_assoc]
theorem w651116 {K m n : Type} [Field K] [Fintype m] [Fintype n] [DecidableEq n] {q r : K} (q0 : q ≠ 0) (w575353 : r ≠ 0) {E E' F : Matrix m n K}
    {G c Γ : Matrix m m K} {α β : Matrix n n K} (i : α * β = 1) (h : q • (E' * α) = G * E) (k : c * q • G = r • Γ) :
    r • F = c * E' ↔ (q * q) • (F * α) = Γ * E := by
  have t : (q * q) • (c * E' * α) = r • (Γ * E) := by
    rw [← Matrix.smul_mul r, ← k, Matrix.mul_assoc c, Matrix.mul_assoc c, Matrix.smul_mul, ← h, smul_smul, Matrix.mul_smul]
  refine ⟨fun u => smul_right_injective _ w575353 ?_, fun u => ?_⟩
  · beta_reduce
    rw [← t, ← u, Matrix.smul_mul, smul_comm]
  · rw [← u, smul_comm r, ← Matrix.smul_mul r] at t
    simpa [Matrix.mul_assoc, i] using congrArg (· * β) (smul_right_injective _ (mul_ne_zero q0 q0) t).symm

end w581521.w556393.w101995

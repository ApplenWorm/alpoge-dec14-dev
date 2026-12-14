import P.M98960
import P.M35399

set_option autoImplicit false
noncomputable section
namespace w581521.w243304.w095124
open w581521.w397618 w581521.w397618.w534253 w581521.w397618.w534253.w558391 MvPolynomial w581521.v132643.B Filter

theorem ext {A B : Type} [CommRing A] [CommRing B] [Algebra w340002 A] [Algebra w340002 B] (g : A →ₐ[w340002] B) (i : Function.Injective g)
    (f : g.Finite) (φ : A →ₐ[w340002] ℂ) : ∃ ψ : B →ₐ[w340002] ℂ, ∀ a, ψ (g a) = φ a := by
  letI := g.toRingHom.toAlgebra
  haveI : Module.Finite A B := f
  haveI := RingHom.ker_isPrime φ
  obtain ⟨Q, -, _, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := B) (RingHom.ker φ) ⊥ fun a h => by
    rw [i (h.trans (map_zero g).symm)]; exact zero_mem _
  haveI : Q.LiesOver (RingHom.ker φ) := ⟨e.symm⟩
  letI : Algebra (A ⧸ RingHom.ker φ) ℂ := (RingHom.kerLift φ.toRingHom).toAlgebra
  haveI := (faithfulSMul_iff_algebraMap_injective (A ⧸ RingHom.ker φ) ℂ).2 (RingHom.kerLift_injective φ.toRingHom)
  haveI : FaithfulSMul (A ⧸ RingHom.ker φ) (B ⧸ Q) := inferInstance
  haveI : Module.IsTorsionFree (A ⧸ RingHom.ker φ) (B ⧸ Q) := Module.isTorsionFree_iff_faithfulSMul.2 this
  let χ : (B ⧸ Q) →ₐ[A ⧸ RingHom.ker φ] ℂ := IsAlgClosed.lift
  have k : ∀ a, χ (Ideal.Quotient.mk Q (g a)) = φ a := fun a => χ.commutes (Ideal.Quotient.mk _ a)
  exact ⟨⟨χ.toRingHom.comp (Ideal.Quotient.mk Q), fun c => by rw [← g.commutes, ← φ.commutes]; exact k _⟩, k⟩
theorem w361913 (B : Type) [CommRing B] [Algebra w340002 B] [Algebra.FiniteType w340002 B] [Countable (B →ₐ[w340002] ℂ)] : Module.Finite w340002 B := by
  nontriviality B
  obtain ⟨_ | s, g, i, f⟩ := exists_finite_inj_algHom_of_fg w340002 B
  · have := f.comp (AlgHom.Finite.of_surjective (Algebra.ofId w340002 _) (C_surjective _))
    rw [Subsingleton.elim (g.comp _) (Algebra.ofId w340002 B)] at this
    exact RingHom.finite_algebraMap.1 this
  · haveI := Complex.ofReal_injective.uncountable
    exact (not_countable (Function.Surjective.countable (f := fun ψ : B →ₐ[w340002] ℂ => ψ (g (X 0))) fun c =>
      let ⟨ψ, h⟩ := ext g i f (aeval fun _ => c); ⟨ψ, (h _).trans (aeval_X _ _)⟩)).elim
theorem w622489 {R S ι : Type} [CommRing R] [CommRing S] [Algebra w340002 R] [Algebra w340002 S] [Algebra R S] [IsScalarTower w340002 R S]
    [Algebra.FiniteType w340002 S] [Fintype ι] (h : ∀ ξ : R → ℂ, {ψ : S →ₐ[w340002] ℂ | ∀ a, ψ (algebraMap R S a) = ξ a}.Countable) (b : ι → S) :
    Ideal.span {r | ∀ i, IsIntegral R (r * b i)} = ⊤ := by_contra fun n => by
  obtain ⟨M, hM, l⟩ := Ideal.exists_le_maximal _ n
  haveI := Algebra.FiniteType.of_restrictScalars_finiteType w340002 R S
  letI := Ideal.Quotient.field M
  haveI := finite_of_finite_type_of_isJacobsonRing w340002 (S ⧸ M)
  choose ξ e using fun a => (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := w340002)).2 (Ideal.Quotient.mk M (algebraMap R S a))
  let I := (M.under R).map (algebraMap R S)
  haveI := (h fun a => ξ a).to_subtype
  haveI : Countable ((S ⧸ I) →ₐ[w340002] ℂ) := Function.Injective.countable (β := {ψ : S →ₐ[w340002] ℂ | ∀ a, ψ (algebraMap R S a) = ξ a})
    (f := fun ψ => ⟨ψ.comp (Ideal.Quotient.mkₐ w340002 I), fun a => Eq.trans (congrArg ψ (Ideal.Quotient.eq.2 (by
      have : algebraMap R S (a - algebraMap w340002 R (ξ a)) = algebraMap R S a - algebraMap w340002 S (ξ a) := by rw [map_sub, ← IsScalarTower.algebraMap_apply]
      exact this ▸ Ideal.mem_map_of_mem _ (Ideal.mem_comap.2 (this ▸ Ideal.Quotient.eq.1 (e a).symm))))) (ψ.commutes (ξ a))⟩)
    fun _ _ q => Ideal.Quotient.algHom_ext _ (congrArg Subtype.val q)
  haveI := w361913 (S ⧸ I)
  haveI := IsArtinianRing.of_finite w340002 (S ⧸ I)
  let F := PrimeSpectrum.comap (algebraMap R S) ⁻¹' {PrimeSpectrum.comap (algebraMap R S) ⟨M, hM.isPrime⟩}
  have s : F ⊆ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) := fun P q => by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    exact Ideal.map_le_iff_le_comap.2 (congrArg PrimeSpectrum.asIdeal q).ge
  haveI := ((Set.finite_range _).subset s).to_subtype
  haveI : T1Space F := ⟨fun ⟨P, q⟩ => by
    obtain ⟨Q, rfl⟩ := s q
    haveI := IsArtinianRing.isMaximal_of_isPrime Q.asIdeal
    convert ((PrimeSpectrum.isClosed_singleton_iff_isMaximal (PrimeSpectrum.comap (Ideal.Quotient.mk I) Q)).2
      (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)).preimage continuous_subtype_val
    ext; simp [Subtype.ext_iff]⟩
  haveI := Algebra.QuasiFiniteAt.of_isOpen_singleton_fiber (R := R) ⟨M, hM.isPrime⟩ (isOpen_discrete (α := F) _)
  obtain ⟨r, r1, r2, w080042⟩ := Algebra.zariskisMainProperty_iff.1 (Algebra.ZariskisMainProperty.of_finiteType (R := R) M)
  choose k w080042 using fun i => w080042 (b i)
  refine r1 (hM.isPrime.mem_of_pow_mem (∑ i, k i) (l (Ideal.subset_span fun i => ?_)))
  obtain ⟨d, q⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (f := k) (fun _ _ => zero_le) (Finset.mem_univ i))
  rw [q, pow_add, mul_assoc]; exact (r2.pow d).mul (w080042 i)
theorem w369382 {U κ κ' : Type} [Finite κ] [Fintype κ'] (a : κ ⊕ κ' → U → ℂ) (h : ∀ ξ : κ → ℂ, {η | ∀ P : MvPolynomial _ w340002, aeval a P = 0 →
    aeval (Sum.elim ξ η) P = 0}.Countable) : ∃ (n : ℕ) (r : Fin n → MvPolynomial _ w340002), (∀ y, ∃ l, aeval a (r l) y ≠ 0) ∧
      ∀ l i, (aeval (R := w340002) (a ∘ .inl)).toRingHom.IsIntegralElem (aeval a (r l * X (.inr i))) := by
  let E := (aeval (R := w340002) a).rangeRestrict
  have w592866 : Function.Surjective E := AlgHom.rangeRestrict_surjective _
  haveI := Algebra.FiniteType.of_surjective E w592866
  letI := (E.comp (rename .inl)).toRingHom.toAlgebra
  haveI := IsScalarTower.of_algHom (E.comp (rename .inl))
  refine (Submodule.mem_span_set'.1 ((Ideal.eq_top_iff_one _).1 (w622489 (R := MvPolynomial κ w340002) (fun ξ =>
    Set.MapsTo.countable_of_injOn (f := fun ψ i => ψ (E (X (.inr i)))) ?_ (fun ψ q ψ' q' z => ?_) (h fun i => ξ (X i)))
    fun i => E (X (.inr i))))).elim fun n ⟨c, g, e⟩ => ?_
  · intro ψ q P z
    rw [← map_zero ψ, ← show E P = 0 from Subtype.ext z]
    exact AlgHom.congr_fun (algHom_ext (g := ψ.comp E) (Sum.forall.2 ⟨fun i => (aeval_X _ _).trans ((q _).symm.trans
      (congrArg (ψ.comp E) (rename_X _ _))), fun i => aeval_X _ _⟩)) P
  · exact AlgHom.ext (w592866.forall.2 (AlgHom.congr_fun (algHom_ext (f := ψ.comp E) (g := ψ'.comp E) (Sum.forall.2 ⟨fun i =>
      rename_X (R := w340002) Sum.inl i ▸ (q _).trans (q' _).symm, congrFun z⟩))))
  choose r hr using fun l => w592866 (g l)
  refine ⟨n, r, fun y => by_contra fun z => ?_, fun l i => ?_⟩
  · have := congrArg (·.1 y) e
    simp only [not_exists, not_not] at z
    simp [← hr, E, z] at this
  · obtain ⟨P, p, q⟩ := (g l).2 i
    have := congrArg (aeval a).range.val.toRingHom q
    rw [← hr, ← map_mul, Polynomial.hom_eval₂] at this
    exact ⟨P, p, Eq.trans (Polynomial.eval₂_congr (RingHom.ext fun s => by exact (aeval_rename Sum.inl a s).symm) (by rfl) rfl) this⟩
variable {T T₁ : w534253} (m : T.w558391) (m₁ : T₁.w558391) {Y : Type} (H : Subalgebra ℂ (Y → ℂ))
def w476996 (x₁ : T₁.X) (x : T.X) : m₁.κ ⊕ m.κ → ℂ := Sum.elim (fun i => T₁.ev x₁ (m₁.z i)) fun i => T.ev x (m.z i)
def E (T : w534253) : T.R →ₐ[w340002] (T.X → ℂ) := Pi.algHom _ _ T.ev
structure v568754 where
  σ : Y → T₁.X
  π : T₁.X → Y
  τ : T₁.X → ℂˣ
  l : Y → T.X
  e : ∀ x, τ x • σ (π x) = x
  e' : ∀ (t : ℂˣ) y, π (t • σ y) = y ∧ τ (t • σ y) = t
  h₁ : ∀ (t : ℂˣ) f, (fun y => T₁.ev (t • σ y) f) ∈ H
  h : ∀ f, (fun y => T.ev (l y) f) ∈ H
  cn : ∀ x₁, ∃ C : Set T.X, C.Countable ∧ ∀ x, (∀ P : MvPolynomial _ w340002, (∀ y (t s : ℂˣ), aeval (w476996 m m₁ (t • σ y) (s • l y)) P = 0) →
    aeval (w476996 m m₁ x₁ x) P = 0) → ∃ (s : ℂˣ), ∃ x' ∈ C, x = s • x'
variable {m m₁ H} (S : v568754 m m₁ H) [IsDomain H] {G : Y → ℂ}
theorem v665726 (g : G ∈ H) (n : G ≠ 0) (a : H) (z : ∀ y, G y ≠ 0 → a.1 y = 0) : a = 0 :=
  (mul_eq_zero.1 (show ⟨G, g⟩ * a = 0 from Subtype.ext (_root_.funext fun y => mul_eq_zero.2 (or_iff_not_imp_left.2 (z y))))).resolve_left
    fun e => n (congrArg Subtype.val e)
namespace v568754
def ζ (i : m₁.κ) (y : Y) : ℂ := T₁.ev (S.σ y) (m₁.z i)
def η (i : m.κ) (y : Y) : ℂ := T.ev (S.l y) (m.z i)
def w161820 (b : ℕ) (W : Y → ℂ) : Prop := W ∈ H ∧ (E T₁).toRingHom.IsIntegralElem fun x => (S.τ x).1 ^ b * W (S.π x)
omit [IsDomain H] in
theorem h₀ (f) : (fun y => T₁.ev (S.σ y) f) ∈ H := by simpa only [one_smul] using S.h₁ 1 f
variable [IsIntegrallyClosed H]
theorem v122109 (g : G ∈ H) (n : G ≠ 0) {k} (hk : ∀ y, G y ≠ 0 → S.ζ k y ≠ 0) {w : {y // G y ≠ 0} → ℂ}
    (w652651 : ∃ n : ℕ, ∃ a ∈ H, ∀ y, G y.1 ^ n * w y = a y.1)
    (i : (aeval (R := w340002) fun i y => S.ζ i y.1 / S.ζ k y.1).toRingHom.IsIntegralElem w) :
    ∀ᶠ b in atTop, ∃ W, S.w161820 b W ∧ ∀ y, W y.1 = S.ζ k y.1 ^ b * w y := by
  have w337609 : ∀ x i, T₁.ev x (m₁.z i) = S.τ x * S.ζ i (S.π x) := fun x i => (congrArg (T₁.ev · _) (S.e x)).symm.trans (w395293 _ _ _)
  let ε := Pi.ringHom fun x : {x // G (S.π x) ≠ 0} => (T₁.ev x.1 : T₁.R →+* ℂ)
  have u : IsUnit (ε (m₁.z k)) := Pi.isUnit_iff.2 fun x => ((w337609 x k).trans_ne (mul_ne_zero (S.τ x).ne_zero (hk _ x.2))).isUnit
  let L := Localization.Away (m₁.z k)
  letI := ε.toAlgebra
  letI := (IsLocalization.Away.lift (S := L) _ u).toAlgebra
  haveI := IsScalarTower.of_algebraMap_eq' (IsLocalization.Away.lift_comp (S := L) _ u).symm
  obtain ⟨P, p, q⟩ := i
  let ρ := Pi.ringHom fun x : {x // G (S.π x) ≠ 0} => Pi.evalRingHom (fun _ : {y // G y ≠ 0} => ℂ) ⟨_, x.2⟩
  obtain ⟨⟨_, b, rfl⟩, P, p, q⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (Rₘ := L) (.powers (m₁.z k)) (ρ w)
    ⟨_, p.map (aeval fun i => algebraMap _ L (m₁.z i) * IsLocalization.Away.invSelf (m₁.z k)).toRingHom, by
      rw [Polynomial.eval₂_map, ← map_zero ρ, ← q, Polynomial.hom_eval₂]
      refine congrArg (Polynomial.eval₂ · _ P) (ringHom_ext (fun c => ?_) fun i => u.mul_left_cancel ?_) <;>
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_X]
      · exact (IsScalarTower.algebraMap_apply T₁.R L _ (algebraMap w340002 _ c)).symm.trans (_root_.funext fun x => (T₁.ev x.1).commutes c)
      · rw [show ε _ = _ from IsScalarTower.algebraMap_apply T₁.R L _ _, ← map_mul, mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one,
          ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
        exact _root_.funext fun x => (w337609 x i).trans (Eq.trans (by rw [w337609, mul_assoc, mul_div_cancel₀ _ (hk _ x.2)]) (show T₁.ev x.1 _ * (_ / _) = _ from rfl))⟩
  let φ (t : ℂˣ) := (Pi.ringHom fun y => (T₁.ev (t • S.σ y) : T₁.R →+* ℂ)).codRestrict H (S.h₁ t)
  let v (y : Y) := (Pi.evalRingHom (fun _ => ℂ) y).comp H.val.toRingHom
  replace q : ∀ (t : ℂˣ) y, (P.map (φ t)).eval₂ (v y.1) (t.1 ^ b * (S.ζ k y.1 ^ b * w y)) = 0 := fun t y => by
    have := congrArg (Pi.evalRingHom _ ⟨t • S.σ y, (S.e' t y).1.symm ▸ y.2⟩) q
    rw [Polynomial.hom_eval₂] at this
    rw [Polynomial.eval₂_map, ← mul_assoc, ← mul_pow, ζ, ← w395293, ← map_pow]
    exact Eq.trans (congrArg (fun y => P.eval₂ _ (_ * w y)) (Subtype.ext (S.e' t y).1.symm)) this
  obtain ⟨d, a, a1, a2⟩ := w652651
  obtain ⟨W, e⟩ := w269095.w463480 (.id H) (p.map (φ 1)) (D := ⟨G, g⟩ ^ d) (x := ⟨_, S.h₀ (m₁.z k)⟩ ^ b * ⟨a, a1⟩)
    (pow_ne_zero _ fun e => n (congrArg Subtype.val e)) (v665726 g n _ fun y z => by
      have := Polynomial.scaleRoots_eval₂_mul (p := P.map (φ 1)) (v y) (S.ζ k y ^ b * w ⟨y, z⟩) (⟨G, g⟩ ^ d)
      replace this := this.trans (mul_eq_zero_of_right _ ((Polynomial.eval₂_congr rfl (by simp) rfl).trans (q 1 ⟨y, z⟩)))
      exact (Polynomial.eval₂_at_apply (v y) _).symm.trans (Eq.trans (congrArg (Polynomial.eval₂ _ · _)
        ((congrArg (_ * ·) (a2 ⟨y, z⟩).symm).trans (mul_left_comm _ _ _))) this))
  replace e : ∀ y, W.1 y.1 = S.ζ k y.1 ^ b * w y := fun y => mul_left_cancel₀ (pow_ne_zero d y.2)
    ((congrArg (·.1 y.1) e).symm.trans ((congrArg (_ * ·) (a2 y).symm).trans (mul_left_comm _ _ _)))
  refine eventually_atTop.2 ⟨b, fun c l => ?_⟩
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' l
  refine ⟨_, ⟨mul_mem (pow_mem (S.h₀ (m₁.z k)) c) W.2, ?_⟩, fun y => (congrArg (_ * ·) (e y)).trans (by rw [pow_add, mul_assoc]; rfl)⟩
  convert RingHom.IsIntegralElem.mul _ ((E T₁).toRingHom.isIntegralElem_map (x := m₁.z k ^ c)) (y := fun x => (S.τ x).1 ^ b * W.1 (S.π x))
    ⟨P, p, _root_.funext fun x => ?_⟩ using 1
  · ext x; simp [E, w337609 x, ζ]; ring
  have := congrArg (v (S.π x)) (v665726 g n ((P.map (φ (S.τ x))).eval ((S.τ x).1 ^ b • W)) fun y z =>
    (Polynomial.eval₂_at_apply (v y) _).symm.trans (Eq.trans (Polynomial.eval₂_congr rfl (by exact congrArg (_ * ·) (e ⟨y, z⟩)) rfl) (q (S.τ x) ⟨y, z⟩)))
  rw [← Polynomial.eval₂_at_apply, Polynomial.eval₂_map] at this
  exact (Polynomial.hom_eval₂ P _ (Pi.evalRingHom (fun _ => ℂ) x) _).trans (Eq.trans (Polynomial.eval₂_congr
    (RingHom.ext fun f => by exact (congrArg (T₁.ev · f) (S.e x)).symm) (by rfl) rfl) this)
def v364617 (b : ℕ) (W : m.κ → Y → ℂ) : Prop := (∀ i, S.w161820 b (W i)) ∧ ∀ i j y, W i y * S.η j y = W j y * S.η i y
omit [IsDomain H] [IsIntegrallyClosed H] S in
theorem w624802 (g : G ∈ H) {ι : Type} {a : ι → {y // G y ≠ 0} → ℂ} (h : ∀ i, ∃ b ∈ H, ∀ y, G y.1 * a i y = b y.1) (P : MvPolynomial ι w340002) :
    ∃ n : ℕ, ∃ b ∈ H, ∀ y, G y.1 ^ n * aeval a P y = b y.1 := by
  induction P using MvPolynomial.induction_on with
  | C q => exact ⟨0, _, H.algebraMap_mem q, fun y => by rw [pow_zero, one_mul, aeval_C]; rfl⟩
  | add P Q u v =>
    obtain ⟨⟨d, b, w747348, w583709⟩, d', b', w462446, w810668⟩ := And.intro u v
    exact ⟨d + d', _, add_mem (mul_mem (pow_mem g d') w747348) (mul_mem (pow_mem g d) w462446), fun y => by simp [← w583709, ← w810668]; ring⟩
  | mul_X P i u =>
    obtain ⟨⟨d, b, w747348, w583709⟩, b', w462446, w810668⟩ := And.intro u (h i)
    exact ⟨d + 1, _, mul_mem w747348 w462446, fun y => by simp [← w583709, ← w810668]; ring⟩
def w097175 (c₁ : m₁.χ) (c : m.χ) : MvPolynomial (m₁.κ ⊕ m.κ) w340002 := rename .inl (monomial c₁.1 1) * rename .inr (monomial c.1 1)
omit [IsDomain H] [IsIntegrallyClosed H] in
theorem v892529 {U : Type} {c₁ c j} {p : U → _ → ℂ} {a : m₁.κ ⊕ Option m.κ → U → ℂ} (hp : ∀ u, ∃ y, ∃ t s : ℂˣ, w476996 m m₁ (t • S.σ y) (s • S.l y) = p u)
    (w986238 : ∀ P y, aeval a (rename (Sum.map id some) P : MvPolynomial _ w340002) y = aeval (p y) P)
    (w464246 : ∀ y, aeval (p y) (w097175 c₁ c) * a (.inr none) y = 1) (w934057 : ∀ y, a (.inr (some j)) y = 1) (ξ : m₁.κ → ℂ) :
    {η | ∀ P : MvPolynomial _ w340002, aeval a P = 0 → aeval (Sum.elim ξ η) P = 0}.Countable := by
  refine (Set.eq_empty_or_nonempty _).elim (fun e => Set.countable_empty.mono e.le) fun ⟨w009972, h₀⟩ => ?_
  have f : ∀ η : Option m.κ → ℂ, (∀ P : MvPolynomial _ w340002, aeval a P = 0 → aeval (Sum.elim ξ η) P = 0) → (∀ P : MvPolynomial _ w340002,
      (∀ y, aeval (p y) P = 0) → aeval (Sum.elim ξ (η ∘ some)) P = 0) ∧ aeval (Sum.elim ξ (η ∘ some)) (w097175 c₁ c) * η none = 1 ∧
      (∃ x, ξ = fun i => T₁.ev x (m₁.z i)) ∧ ∃ x, η ∘ some = fun i => T.ev x (m.z i) := fun η q => by
    have e : ∀ P : MvPolynomial _ w340002, aeval (Sum.elim ξ η) (rename (Sum.map id some) P) = aeval (Sum.elim ξ (η ∘ some)) P := fun P => by
      rw [aeval_rename, Sum.elim_comp_map, Function.comp_id]
    have w674330 := fun P (z : ∀ y, aeval (p y) P = 0) => (e P).symm.trans (q _ (_root_.funext fun y => (w986238 P y).trans (z y)))
    have w399631 := q (rename (Sum.map id some) (w097175 c₁ c) * X (.inr none) - 1) (_root_.funext fun y => by
      rw [map_sub, map_mul, aeval_X, map_one, Pi.sub_apply, Pi.mul_apply, w986238]; exact sub_eq_zero.2 (w464246 y))
    rw [map_sub, map_mul, aeval_X, map_one, e, sub_eq_zero] at w399631
    have w514551 := left_ne_zero_of_mul_eq_one w399631
    simp only [w097175, map_mul, aeval_rename, aeval_monomial, map_one, one_mul, Finsupp.prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at w514551
    refine ⟨w674330, w399631, (m₁.w715738 _).2 ⟨⟨_, c₁.2, fun i s => ne_zero_pow (Finsupp.mem_support_iff.1 s) (w514551.1 i s)⟩, fun P z => ?_⟩,
      (m.w715738 _).2 ⟨⟨_, c.2, fun i s => ne_zero_pow (Finsupp.mem_support_iff.1 s) (w514551.2 i s)⟩, fun P z => ?_⟩⟩
    · simpa only [aeval_rename, Sum.elim_comp_inl] using w674330 (rename .inl P) fun y => by
        obtain ⟨_, _, _, e⟩ := hp y
        rw [← e, aeval_rename, w476996, Sum.elim_comp_inl, ← comp_aeval_apply, z, map_zero]
    · simpa only [aeval_rename, Sum.elim_comp_inr] using w674330 (rename .inr P) fun y => by
        obtain ⟨_, _, _, e⟩ := hp y
        rw [← e, aeval_rename, w476996, Sum.elim_comp_inr, ← comp_aeval_apply, z, map_zero]
  obtain ⟨x₁, rfl⟩ := (f _ h₀).2.2.1
  obtain ⟨C, c1, c2⟩ := S.cn x₁
  refine ((c1.image fun x i => T.ev x (m.z i) / T.ev x (m.z j)).image fun v (o : Option m.κ) =>
    o.elim (aeval (Sum.elim (fun i => T₁.ev x₁ (m₁.z i)) v) (w097175 c₁ c))⁻¹ v).mono fun η q => ?_
  obtain ⟨w674330, w399631, -, x, e⟩ := f η q
  obtain ⟨s, x, u, rfl⟩ := c2 x fun P z => by rw [w476996, ← e]; exact w674330 P fun y => by obtain ⟨_, _, _, e⟩ := hp y; rw [← e, z]
  have := q (X (.inr (some j)) - 1) (_root_.funext fun y => by simp [w934057])
  rw [map_sub, aeval_X, map_one, sub_eq_zero, Sum.elim_inr, show η (some j) = _ from congrFun e j, w395293] at this
  exact ⟨η ∘ some, ⟨x, u, _root_.funext fun i => by simp only [e, w395293, eq_inv_of_mul_eq_one_left this, div_eq_inv_mul]⟩,
    _root_.funext (Option.forall.2 ⟨(eq_inv_of_mul_eq_one_right w399631).symm, fun _ => rfl⟩)⟩
theorem w667821 (c₁ : m₁.χ) (c : m.χ) (k j) : ∀ᶠ b in atTop, ∃ s : Set (m.κ → Y → ℂ), s.Finite ∧ (∀ W ∈ s, S.v364617 b W) ∧
    ∀ y, T₁.ev (S.σ y) (m₁.v454453 c₁) * S.ζ k y * (T.ev (S.l y) (m.v454453 c) * S.η j y) ≠ 0 → ∃ W ∈ s, ∃ i, W i y ≠ 0 := by
  classical
  obtain ⟨G, w659517⟩ : ∃ G : Y → ℂ, ∀ y, T₁.ev (S.σ y) (m₁.v454453 c₁) * S.ζ k y * (T.ev (S.l y) (m.v454453 c) * S.η j y) = G y := ⟨_, fun _ => rfl⟩
  have g : G ∈ H := Set.mem_of_eq_of_mem (_root_.funext w659517).symm
    (mul_mem (mul_mem (S.h₀ (m₁.v454453 c₁)) (S.h₀ (m₁.z k))) (mul_mem (S.h (m.v454453 c)) (S.h (m.z j))))
  simp only [w659517]
  by_cases n : G = 0
  · exact .of_forall fun _ => ⟨∅, Set.finite_empty, by simp [n]⟩
  have nz := fun y : {y // G y ≠ 0} => (mul_ne_zero_iff.1 ((w659517 y).trans_ne y.2)).imp mul_ne_zero_iff.1 mul_ne_zero_iff.1
  have w717726 : ∀ x₁ x, aeval (w476996 m m₁ x₁ x) (w097175 c₁ c) = T₁.ev x₁ (m₁.v454453 c₁) * T.ev x (m.v454453 c) := fun x₁ x => by
    simp [w097175, aeval_rename, aeval_monomial, w476996, w558391.v454453, Finsupp.prod, -rename_monomial]
  let p (y : {y // G y ≠ 0}) := w476996 m m₁ ((Units.mk0 _ (nz y).1.2)⁻¹ • S.σ y) ((Units.mk0 _ (nz y).2.2)⁻¹ • S.l y)
  let a : m₁.κ ⊕ Option m.κ → {y // G y ≠ 0} → ℂ := Sum.elim (fun i y => S.ζ i y / S.ζ k y)
    fun o y => o.elim (aeval (p y) (w097175 c₁ c))⁻¹ fun i => S.η i y / S.η j y
  have w986238 : ∀ P y, aeval a (rename (Sum.map id some) P : MvPolynomial _ w340002) y = aeval (p y) P := fun P y => by
    rw [aeval_rename]
    exact (comp_aeval_apply _ (Pi.evalAlgHom w340002 (fun _ => ℂ) y) P).trans (congrArg (aeval · P) (_root_.funext (Sum.forall.2
      ⟨fun i => by simp [a, p, w476996, w395293, ζ, div_eq_inv_mul], fun i => by simp [a, p, w476996, w395293, η, div_eq_inv_mul]⟩)))
  have f670928 : ∀ y, aeval (p y) (w097175 c₁ c) * (S.ζ k y ^ (c₁.1.degree + 1) * S.η j y ^ (c.1.degree + 1)) = G y := fun y => by
    obtain ⟨⟨-, u⟩, -, v⟩ := nz y
    simp only [p, w717726, w192080 (m.w037928 _), w192080 (m₁.w037928 _), ← w659517, Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow]; field_simp; ring
  have p0 := fun y => left_ne_zero_of_mul ((f670928 y).trans_ne y.2)
  obtain ⟨N, r, r1, r2⟩ := w369382 a (S.v892529 (fun y => ⟨_, _, _, rfl⟩) w986238 (fun y => mul_inv_cancel₀ (p0 y)) fun y => div_self (nz y).2.2)
  have w652651 := w624802 g (a := a) fun i => by
    rcases i with i | _ | i
    · exact ⟨_, mul_mem (mul_mem (S.h₀ (m₁.v454453 c₁)) (S.h₀ (m₁.z i))) (mul_mem (S.h (m.v454453 c)) (S.h (m.z j))), fun y => by
        rw [← w659517, mul_right_comm, mul_assoc _ (S.ζ _ _)]; exact congrArg (_ * · * _) (mul_div_cancel₀ _ (nz y).1.2)⟩
    · exact ⟨_, mul_mem (pow_mem (S.h₀ (m₁.z k)) (c₁.1.degree + 1)) (pow_mem (S.h (m.z j)) (c.1.degree + 1)), fun y =>
        (mul_inv_eq_iff_eq_mul₀ (p0 y)).2 ((f670928 y).symm.trans (mul_comm _ _))⟩
    · exact ⟨_, mul_mem (mul_mem (S.h₀ (m₁.v454453 c₁)) (S.h₀ (m₁.z k))) (mul_mem (S.h (m.v454453 c)) (S.h (m.z i))), fun y => by
        rw [← w659517, mul_assoc, mul_assoc _ (S.η _ _)]; exact congrArg (fun t => _ * (_ * t)) (mul_div_cancel₀ _ (nz y).2.2)⟩
  filter_upwards [eventually_all.2 fun l => eventually_all.2 fun i => S.v122109 g n (fun y z => (nz ⟨y, z⟩).1.2) (w652651 _) (r2 l (some i))] with b q
  choose W w247127 w187560 using q
  simp only [map_mul, aeval_X, Pi.mul_apply] at w187560
  refine ⟨_, Set.finite_range W, Set.forall_mem_range.2 fun l => ⟨w247127 l, fun i i' y => sub_eq_zero.1 (congrArg (·.1 y) (v665726 g n
    (⟨_, (w247127 l i).1⟩ * ⟨_, S.h (m.z i')⟩ - ⟨_, (w247127 l i').1⟩ * ⟨_, S.h (m.z i)⟩) fun y z => ?_))⟩, fun y z => (r1 ⟨y, z⟩).elim fun l u => ⟨_, ⟨l, rfl⟩, j,
      (w187560 l j ⟨y, z⟩).trans_ne (mul_ne_zero (pow_ne_zero _ (nz ⟨y, z⟩).1.2) (mul_ne_zero u (div_ne_zero (nz ⟨y, z⟩).2.2 (nz ⟨y, z⟩).2.2)))⟩⟩
  change W l i y * S.η i' y - W l i' y * S.η i y = 0
  simp only [w187560 l _ ⟨y, z⟩, a, Sum.elim_inr, Option.elim]; ring
theorem v738330 : ∃ b > 0, ∃ (N : ℕ) (W : Fin N → m.κ → Y → ℂ), (∀ a, S.v364617 b (W a)) ∧ ∀ y, ∃ a i, W a i y ≠ 0 := by
  obtain ⟨b, p, q⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun v : m₁.χ × m.χ × m₁.κ × m.κ => S.w667821 v.1 v.2.1 v.2.2.1 v.2.2.2)).exists
  choose s s1 s2 w624511 using q
  obtain ⟨N, W, e⟩ := (Set.finite_iUnion s1).fin_embedding
  refine ⟨b, p, N, W, fun a => let ⟨v, u⟩ := Set.mem_iUnion.1 (e.le ⟨a, rfl⟩); s2 v _ u, fun y => ?_⟩
  obtain ⟨⟨c₁, k₁, n₁⟩, c, k, n⟩ := And.intro ((m₁.w715738 _).1 ⟨S.σ y, rfl⟩).1 ((m.w715738 _).1 ⟨S.l y, rfl⟩).1
  obtain ⟨⟨i, u⟩, j, v⟩ := And.intro (m₁.w096560 (S.σ y)) (m.w096560 (S.l y))
  obtain ⟨_, t, z⟩ := w624511 (⟨c₁, k₁⟩, ⟨c, k⟩, i, j) y (mul_ne_zero (mul_ne_zero ((m₁.w168800 (T₁.ev _ : T₁.R →+* ℂ)).2 n₁) u)
    (mul_ne_zero ((m.w168800 (T.ev _ : T.R →+* ℂ)).2 n) v))
  obtain ⟨a, rfl⟩ := e.ge (Set.mem_iUnion_of_mem _ t)
  exact ⟨a, z⟩
end v568754

end w581521.w243304.w095124

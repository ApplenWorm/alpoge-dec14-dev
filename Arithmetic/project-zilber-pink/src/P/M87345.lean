import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.w245920.U
open Cardinal Polynomial Filter Function
open scoped PowerSeries
variable {R S : Type} [CommRing R] [CommRing S] {k k' : Type} [Field k] [Field k']

theorem v105279 {T : Type} [CommRing T] (f : R →+* S) (g : R →+* T) (h : ∀ a, f a = 0 ↔ g a = 0) :
    ∃ g' : f.range →+* T, Injective g' ∧ ∀ a, g' (f.rangeRestrict a) = g a := by
  obtain ⟨g', e⟩ : ∃ g' : f.range →+* T, ∀ a, g' (f.rangeRestrict a) = g a := ⟨_, RingHom.liftOfSurjective_comp_apply
    f.rangeRestrict f.rangeRestrict_surjective ⟨g, fun a c => (h a).1 (congrArg Subtype.val c)⟩⟩
  refine ⟨g', (injective_iff_map_eq_zero _).2 fun a c => ?_, e⟩
  obtain ⟨a, rfl⟩ := f.rangeRestrict_surjective a
  exact Subtype.ext ((h a).2 ((e a).symm.trans c))
theorem w749428 [IsDomain S] [IsAlgClosed k] (f : R →+* S) (g : R →+* k) (h : ∀ a, f a = 0 ↔ g a = 0)
    (alg : ∀ a : S, IsAlgebraic f.range a) : ∃ s : S →+* k, ∀ a, s (f a) = g a := by
  obtain ⟨g', i, e⟩ := v105279 f g h
  let _ := g'.toAlgebra
  have : Module.IsTorsionFree f.range k := Module.isTorsionFree_iff_algebraMap_injective.2 i
  have : Module.IsTorsionFree f.range S := Module.isTorsionFree_iff_algebraMap_injective.2 Subtype.val_injective
  have : Algebra.IsAlgebraic f.range S := ⟨alg⟩
  obtain ⟨s⟩ : Nonempty (S →ₐ[f.range] k) := ⟨IsAlgClosed.lift⟩
  exact ⟨s, fun a => (s.commutes (f.rangeRestrict a)).trans (e a)⟩
theorem v939934 [IsAlgClosed k] [IsAlgClosed k'] [Countable R] (c : #k = 𝔠) (c' : #k' = 𝔠) (f : R →+* k) (g : R →+* k')
    (h : ∀ a, f a = 0 ↔ g a = 0) : ∃ ρ : k ≃+* k', ∀ a, ρ (f a) = g a := by
  obtain ⟨g', i, e⟩ := v105279 f g h
  let _ := g'.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective f.range k').2 i
  have : Countable f.range := f.rangeRestrict_surjective.countable
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis f.range k
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis f.range k'
  obtain ⟨b⟩ := Cardinal.eq.1 ((IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs mk_le_aleph0
    (aleph0_lt_continuum.trans_eq c.symm)).symm.trans ((c.trans c'.symm).trans
      (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht mk_le_aleph0 (aleph0_lt_continuum.trans_eq c'.symm))))
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  have E := hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv f.range b).trans ht.1.aevalEquiv)
  exact ⟨IsAlgClosure.equivOfEquiv k k' E.toRingEquiv, fun a => (IsAlgClosure.equivOfEquiv_algebraMap k k' E.toRingEquiv
    (algebraMap f.range _ (f.rangeRestrict a))).trans ((congrArg (algebraMap _ k') (E.commutes _)).trans (e a))⟩
theorem w729129 {α : Type} (h : #α ≤ 𝔠) : #(ℕ → α) ≤ 𝔠 := by
  rw [← power_def, mk_nat]
  exact (power_le_power_right h).trans_eq continuum_power_aleph0
theorem w481649 (h : #k ≤ 𝔠) : #(AlgebraicClosure k) ≤ 𝔠 :=
  (Algebra.IsAlgebraic.cardinalMk_le_max k _).trans (max_le h aleph0_le_continuum)
theorem w884758 [IsDomain S] (h : #S ≤ 𝔠) : ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (i : S →+* L), Injective i ∧ #L ≤ 𝔠 :=
  ⟨AlgebraicClosure (FractionRing S), inferInstance, inferInstance, (algebraMap (FractionRing S) _).comp (algebraMap S _),
    (algebraMap (FractionRing S) _).injective.comp (IsFractionRing.injective S _), w481649 ((mk_fractionRing S).trans_le h)⟩
theorem v602423 [Countable R] (c : #k ≤ 𝔠) (f : R →+* k) (g : R →+* ℂ) (h : ∀ a, f a = 0 ↔ g a = 0) :
    ∃ s : k →+* ℂ, ∀ a, s (f a) = g a := by
  obtain ⟨L, _, _, i, hi, l⟩ := w884758 (S := MvPolynomial ℂ k)
    (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le c mk_complex.le) aleph0_le_continuum))
  obtain ⟨ρ, e⟩ := v939934 (l.antisymm (mk_complex.ge.trans (mk_le_of_injective (hi.comp MvPolynomial.X_injective)))) mk_complex
    ((i.comp MvPolynomial.C).comp f) g fun a => (_root_.map_eq_zero (i.comp MvPolynomial.C)).trans (h a)
  exact ⟨ρ.toRingHom.comp (i.comp MvPolynomial.C), e⟩
theorem w857491 {M : Type} [Monoid M] {t : ℕ → M} {p : ℕ} (h : ∀ j, t (j + 1) ^ p = t j) (i n : ℕ) : t (i + n) ^ p ^ n = t i := by
  induction n with
  | zero => rw [pow_zero, pow_one, add_zero]
  | succ n ih => rw [pow_succ', pow_mul, ← add_assoc, h, ih]
theorem v852754 {F : Type} [Field F] [IsAlgClosed k'] (e : F →+* k) (g : F →+* k') (alg : ∀ a, e.IsIntegralElem a) {p : ℕ}
    (hp : p.Prime) (o : p ≠ 2) {x : F} (hx : ∀ b, b ^ p ≠ x) {t : ℕ → k} {τ : ℕ → k'} (t0 : t 0 = e x)
    (t1 : ∀ j, t (j + 1) ^ p = t j) (w416359 : τ 0 = g x) (w565506 : ∀ j, τ (j + 1) ^ p = τ j) :
    ∃ s : k →+* k', (∀ a, s (e a) = g a) ∧ ∀ j, s (t j) = τ j := by
  let _ := e.toAlgebra
  let _ := g.toAlgebra
  have w022064 : ∀ {M : Type} [Field M] [Algebra F M] {t : ℕ → M}, t 0 = algebraMap F M x → (∀ j, t (j + 1) ^ p = t j) →
      ∀ j, aeval (t j) (X ^ p ^ j - C x) = 0 := fun a b j => by
    rw [map_sub, map_pow, aeval_X, aeval_C, ← a, ← w857491 b 0 j, zero_add, sub_self]
  choose s hs using fun j => IntermediateField.exists_algHom_of_splits_of_aeval (F := F) (E := k) (K := k')
    (fun a => ⟨alg a, IsAlgClosed.splits _⟩) (x := t j) (y := τ j) (by
      rw [← minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime_pow_of_ne_two hp o j hx) (w022064 t0 t1 j)
        (monic_X_pow_sub_C x (pow_ne_zero j hp.ne_zero))]
      exact w022064 w416359 w565506 j)
  have ev : ∀ G : MvPolynomial ℕ F, ∀ᶠ j in atTop, s j (MvPolynomial.aeval t G) = MvPolynomial.aeval τ G := fun G => by
    induction G using MvPolynomial.induction_on with
    | C a => exact .of_forall fun j => by rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, AlgHom.commutes]
    | add _ _ u v =>
      filter_upwards [u, v] with j a b
      rw [map_add, map_add, map_add, a, b]
    | mul_X G i u =>
      filter_upwards [u, eventually_ge_atTop i] with j a b
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le b
      rw [map_mul, map_mul, map_mul, a, MvPolynomial.aeval_X, MvPolynomial.aeval_X, ← w857491 t1 i n, map_pow, hs, w857491 w565506]
  obtain ⟨σ, h⟩ := w749428 (MvPolynomial.aeval (R := F) t).toRingHom (MvPolynomial.aeval (R := F) τ).toRingHom
    (fun G => (ev G).exists.elim fun j c => (_root_.map_eq_zero (s j)).symm.trans (Eq.congr_left c)) fun a =>
      (IsIntegral.map_of_comp_eq (R := F) ((MvPolynomial.aeval (R := F) t).toRingHom.rangeRestrict.comp MvPolynomial.C)
        (RingHom.id k) (RingHom.ext fun b => MvPolynomial.aeval_C t b) (alg a)).isAlgebraic
  exact ⟨σ, fun a => (congrArg σ (MvPolynomial.aeval_C t a)).symm.trans ((h (.C a)).trans (MvPolynomial.aeval_C τ a)),
    fun j => (congrArg σ (MvPolynomial.aeval_X t j)).symm.trans ((h (.X j)).trans (MvPolynomial.aeval_X τ j))⟩
theorem w354124 [IsDomain R] [Algebra R⟦X⟧ k] [IsFractionRing R⟦X⟧ k] {p : ℕ} (hp : p.Prime) (b : k) :
    b ^ p ≠ algebraMap R⟦X⟧ k PowerSeries.X := fun e => by
  obtain ⟨a, c, c0, rfl⟩ := IsFractionRing.div_surjective (A := R⟦X⟧) b
  rw [div_pow, div_eq_iff (pow_ne_zero _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors c0)), ← map_pow, ← map_pow,
    ← map_mul] at e
  replace e := IsFractionRing.injective _ _ e
  replace c0 := nonZeroDivisors.ne_zero c0
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (mt PowerSeries.order_eq_top.1 c0)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (mt PowerSeries.order_eq_top.1 (ne_zero_pow hp.ne_zero
    (e.trans_ne (mul_ne_zero PowerSeries.X_ne_zero (pow_ne_zero p c0)))))
  have := congrArg PowerSeries.order e
  rw [PowerSeries.order_mul, PowerSeries.order_pow, PowerSeries.order_pow, PowerSeries.order_X, ← hn, ← hm, nsmul_eq_mul,
    nsmul_eq_mul] at this
  replace this : p * m = 1 + p * n := by exact_mod_cast this
  exact hp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_right p n)).1 (this ▸ dvd_mul_right p m))
theorem v159054 (n : ℕ) (f : R⟦X⟧) : PowerSeries.X ^ n ∣ f - (PowerSeries.trunc n f : R⟦X⟧) :=
  ⟨_, sub_eq_of_eq_add (PowerSeries.eq_X_pow_mul_shift_add_trunc n f)⟩
theorem v054060 (I : ℕ → Ideal S) (sep : ∀ x y, (∀ n, x - y ∈ I n) → x = y) (w619158 : ∀ x : ℕ → S,
    (∀ n m, n ≤ m → x m - x n ∈ I n) → ∃ y, ∀ n, y - x n ∈ I n) (c : R[X] →+* S) (h : ∀ n, c X ^ n ∈ I n) :
    ∃ ψ : R⟦X⟧ →+* S, ∀ n f (g : R[X]), PowerSeries.X ^ n ∣ f - (g : R⟦X⟧) → ψ f - c g ∈ I n := by
  have k : ∀ n (f : R⟦X⟧) (g g' : R[X]), PowerSeries.X ^ n ∣ f - (g : R⟦X⟧) → PowerSeries.X ^ n ∣ f - (g' : R⟦X⟧) →
      c g' - c g ∈ I n := fun n f g g' a b => by
    obtain ⟨q, e⟩ : X ^ n ∣ g' - g := X_pow_dvd_iff.2 fun d l => by
      have := PowerSeries.X_pow_dvd_iff.1 (dvd_sub a b) d l
      rwa [sub_sub_sub_cancel_left, map_sub, coeff_coe, coeff_coe, ← coeff_sub] at this
    rw [← map_sub, e, map_mul, map_pow]
    exact Ideal.mul_mem_right _ _ (h n)
  choose ψ hψ using fun f : R⟦X⟧ => w619158 (fun n => c (PowerSeries.trunc n f)) fun n m l =>
    k n f _ _ (v159054 n f) ((pow_dvd_pow _ l).trans (v159054 m f))
  have s : ∀ n f (g : R[X]), PowerSeries.X ^ n ∣ f - (g : R⟦X⟧) → ψ f - c g ∈ I n := fun n f g a => by
    have := add_mem (hψ f n) (k n f _ _ a (v159054 n f))
    rwa [sub_add_sub_cancel] at this
  refine ⟨RingHom.mk' ⟨⟨ψ, (sep _ _ fun n => s n 1 1 (by simp)).trans c.map_one⟩, fun f g => sep _ _ fun n => ?_⟩
    fun f g => sep _ _ fun n => ?_, s⟩
  · have := sub_mem (s n (f * g) (PowerSeries.trunc n f * PowerSeries.trunc n g) ((dvd_add ((v159054 n f).mul_right g)
      ((v159054 n g).mul_left (PowerSeries.trunc n f))).trans (by rw [coe_mul]; exact dvd_of_eq (by ring))))
      (add_mem (Ideal.mul_mem_right (ψ g) _ (hψ f n)) (Ideal.mul_mem_left _ (c (PowerSeries.trunc n f)) (hψ g n)))
    exact (congrArg (· ∈ I n) (show _ = ψ (f * g) - ψ f * ψ g by rw [map_mul]; ring)).mp this
  have := sub_mem (hψ (f + g) n) (add_mem (hψ f n) (hψ g n))
  exact (congrArg (· ∈ I n) (show _ = ψ (f + g) - (ψ f + ψ g) by rw [map_add, map_add]; ring)).mp this
open WittVector in
theorem w488423 (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] : ∃ ψ : (WittVector p R)⟦X⟧ →+* WittVector p R⟦X⟧,
    ψ PowerSeries.X = teichmuller p PowerSeries.X ∧ ∀ f, (ψ f).coeff 0 = PowerSeries.map WittVector.constantCoeff f := by
  have m : ∀ n (x y : WittVector p R⟦X⟧), x - y ∈ RingHom.ker (WittVector.map (Ideal.Quotient.mk
      (Ideal.span {(PowerSeries.X : R⟦X⟧) ^ n}))) ↔ ∀ i, ∀ d < n, PowerSeries.coeff d (x.coeff i) = PowerSeries.coeff d (y.coeff i) :=
    fun n x y => by
      rw [RingHom.sub_mem_ker_iff, WittVector.ext_iff]
      simp only [WittVector.map_coeff, Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff, map_sub, sub_eq_zero]
  obtain ⟨ψ, h⟩ := v054060 (fun n => RingHom.ker (WittVector.map (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : R⟦X⟧) ^ n}))))
    (fun x y h => WittVector.ext fun i => PowerSeries.ext fun d => (m (d + 1) x y).1 (h (d + 1)) i d d.lt_succ_self)
    (fun x h => ⟨WittVector.mk p fun i => PowerSeries.mk fun d => PowerSeries.coeff d ((x (d + 1)).coeff i), fun n =>
      (m _ _ _).2 fun i d l => by
        rw [WittVector.coeff_mk, PowerSeries.coeff_mk]
        exact ((m _ _ _).1 (h (d + 1) n l) i d d.lt_succ_self).symm⟩)
    (eval₂RingHom (WittVector.map PowerSeries.C) (teichmuller p PowerSeries.X)) fun n => by
      rw [coe_eval₂RingHom, eval₂_X, ← map_pow, RingHom.mem_ker, map_teichmuller,
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), teichmuller_zero]
  have e : WittVector.constantCoeff.comp (eval₂RingHom (WittVector.map (p := p) (PowerSeries.C (R := R)))
      (teichmuller p PowerSeries.X)) = (PowerSeries.map WittVector.constantCoeff).comp coeToPowerSeries.ringHom :=
    ringHom_ext (fun a => by simp) (by simp)
  refine ⟨ψ, Eq.trans (WittVector.ext fun i => PowerSeries.ext fun d => (m (d + 1) _ _).1 (h (d + 1) _ X (by simp)) i d
    d.lt_succ_self) (eval₂_X _ _), fun f => PowerSeries.ext fun d => ((m _ _ _).1 (h (d + 1) f _ (v159054 _ f)) 0 d
      d.lt_succ_self).trans ((congrArg (PowerSeries.coeff d) (RingHom.congr_fun e _)).trans ?_)⟩
  simp [PowerSeries.coeff_trunc]

end w581521.w245920.U

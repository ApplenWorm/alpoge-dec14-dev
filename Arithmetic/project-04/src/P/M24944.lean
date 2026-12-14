import Mathlib

set_option autoImplicit false
noncomputable section
namespace w803620.w670903
open Polynomial IntermediateField
section
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
theorem v418731 [Module.Finite R B] (P : Ideal B) [P.IsMaximal] (c : ∀ n : ℕ, (n : B) ∈ P → n = 0) {h : B} (n : h ∉ P) : ∃ β : B, ∀ θ, θ - h * β ∈ P →
    θ ∉ P ∧ (∀ b, ∃ g : R[X], b - aeval θ g ∈ P) ∧ ∃ g : R[X], aeval θ g ∈ P ∧ aeval θ g.derivative ∉ P := by
  have : (P.under R).IsMaximal := Ideal.IsMaximal.under R P
  let _ := Ideal.Quotient.field P
  let _ := Ideal.Quotient.field (P.under R)
  have : CharZero (B ⧸ P) := charZero_of_inj_zero fun m t => c m (Ideal.Quotient.eq_zero_iff_mem.1 ((map_natCast _ m).trans t))
  have : CharZero (R ⧸ P.under R) := (algebraMap (R ⧸ P.under R) (B ⧸ P)).charZero
  obtain ⟨α, a0, a⟩ : ∃ α : B ⧸ P, α ≠ 0 ∧ (R ⧸ P.under R)⟮α⟯ = ⊤ := by
    obtain ⟨α, a⟩ := Field.exists_primitive_element (R ⧸ P.under R) (B ⧸ P)
    by_cases z : α = 0
    · exact ⟨1, one_ne_zero, by rwa [z, adjoin_zero, ← adjoin_one] at a⟩
    · exact ⟨α, z, a⟩
  obtain ⟨β, e⟩ := Ideal.Quotient.mk_surjective (α / Ideal.Quotient.mk P h)
  refine ⟨β, fun θ t => ?_⟩
  rw [← Ideal.Quotient.eq, map_mul, e, mul_div_cancel₀ _ (mt Ideal.Quotient.eq_zero_iff_mem.1 n)] at t
  have ev : ∀ g : R[X], Ideal.Quotient.mk P (aeval θ g) = aeval α (g.map (algebraMap R (R ⧸ P.under R))) := fun g => by
    rw [aeval_map_algebraMap, ← t]
    exact (aeval_algHom_apply (Ideal.Quotient.mkₐ R P) θ g).symm
  have s := map_surjective (algebraMap R (R ⧸ P.under R)) Ideal.Quotient.mk_surjective
  simp only [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ev, t, ← derivative_map]
  obtain ⟨G, hG⟩ := s (minpoly _ α)
  refine ⟨a0, fun b => ?_, G, by rw [hG]; exact ⟨minpoly.aeval _ α, (Algebra.IsSeparable.isSeparable _ α).aeval_derivative_ne_zero (minpoly.aeval _ α)⟩⟩
  obtain ⟨g, q⟩ := ((adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic α)).trans (Algebra.adjoin_singleton_eq_range_aeval _ α)).le
    (a.ge (mem_top (x := Ideal.Quotient.mk P b)))
  obtain ⟨g, rfl⟩ := s g
  exact ⟨g, sub_eq_zero.2 (Eq.symm q)⟩

theorem w453116 {P : Ideal B} [p : P.IsPrime] {θ : B} {u : R} {χ g : R[X]} {r : ℕ} (n : θ ∉ P) (m : algebraMap R B u ∈ P) (a : ∀ b ∈ P, algebraMap R B u ∣ θ * b) (s : ∀ b, ∃ g : R[X], b - aeval θ g ∈ P)
    (c : ∀ b, ∃ q : R[X], algebraMap R B u ^ r * b = aeval θ q) (d : ∀ q : R[X], aeval θ q = 0 ↔ χ ∣ q) (w586492 : aeval θ g ∈ P) (g1 : aeval θ g.derivative ∉ P) : aeval θ χ.derivative ∉ P := by
  have it : ∀ j b, ∃ (q : R[X]) (b' : B), θ ^ j * b = aeval θ q + algebraMap R B u ^ j * b' := fun j b => by
    induction j with
    | zero => exact ⟨0, b, by simp⟩
    | succ j ih =>
      obtain ⟨q, b', e⟩ := ih
      obtain ⟨w, t⟩ := s b'
      obtain ⟨y, z⟩ := a _ t
      exact ⟨X * q + C u ^ j * X * w, y, by simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]; linear_combination θ * e + algebraMap R B u ^ j * z⟩
  obtain ⟨y, z⟩ := a _ w586492
  obtain ⟨q, b', e⟩ := it r y
  obtain ⟨q', e'⟩ := c b'
  obtain ⟨w, t⟩ := (d (X ^ (r + 1) * g - C u * (q + q'))).1 (by
    simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]
    linear_combination θ ^ r * z + algebraMap R B u * e + algebraMap R B u * e')
  have := congrArg (fun x => aeval θ (derivative x)) t
  simp only [derivative_mul, derivative_C, map_sub, map_add (aeval θ), map_mul, map_pow, aeval_X, aeval_C, (d χ).2 dvd_rfl, zero_mul, zero_add, add_zero] at this
  refine fun o => (p.mem_or_mem (x := θ ^ (r + 1)) ?_).elim (fun v => n (p.mem_of_pow_mem _ v)) g1
  rw [eq_sub_of_add_eq' (eq_add_of_sub_eq this)]
  exact sub_mem (add_mem (P.mul_mem_right _ o) (P.mul_mem_right _ m)) (P.mul_mem_left _ w586492)
end

variable {F K : Type} [Field F] [Field K] [Algebra F K]
theorem v004607 (O : ValuationSubring K) [IsDiscreteValuationRing O] : WfDvdMonoid (O.comap (algebraMap F K)) := by
  let f : O.comap (algebraMap F K) →+* O := (algebraMap F K).restrict _ _ fun _ h => h
  refine Subrelation.wf (q := DvdNotUnit) ?_ (InvImage.wf f wellFounded_dvdNotUnit)
  rintro a b ⟨n, x, s, rfl⟩
  refine ⟨fun t => n (Subtype.ext ((_root_.map_eq_zero (algebraMap F K)).1 (congrArg Subtype.val t))), f x, fun t => s ?_, map_mul f a x⟩
  obtain ⟨y, t⟩ := t.exists_right_inv
  have t : algebraMap F K x * y = 1 := congrArg Subtype.val t
  exact .of_mul_eq_one ⟨x.1⁻¹, show algebraMap F K x.1⁻¹ ∈ O by rw [map_inv₀, ← eq_inv_of_mul_eq_one_right t]; exact y.2⟩
    (Subtype.ext (mul_inv_cancel₀ ((_root_.map_ne_zero _).1 (left_ne_zero_of_mul_eq_one t))))
theorem w219048 {B : Type} [CommRing B] [IsDedekindDomain B] [Algebra B K] [IsFractionRing B K] (O : ValuationSubring K) (h : ∀ b, algebraMap B K b ∈ O) {u : B} (n : u ≠ 0)
    (l : O.valuation (algebraMap B K u) < 1) : ∃ P : Ideal B, P.IsMaximal ∧ (∀ b, b ∉ P ↔ O.valuation (algebraMap B K b) = 1) ∧ ∀ x, x ∈ O ↔ ∃ a, ∃ s ∉ P, x * algebraMap B K s = algebraMap B K a := by
  let P := (IsLocalRing.maximalIdeal O).comap ((algebraMap B K).codRestrict O h)
  have e : ∀ b, b ∉ P ↔ O.valuation (algebraMap B K b) = 1 := fun b => not_not.trans (O.valuation_eq_one_iff ⟨_, h b⟩)
  have z : P ≠ ⊥ := fun t => l.ne ((e u).1 (t ▸ n))
  have v := fun b => (O.valuation_le_one_iff _).2 (h b)
  refine ⟨P, Ideal.IsPrime.isMaximal inferInstance z, e, fun x => ⟨fun m => ?_, fun ⟨a, s, p, t⟩ => (O.valuation_le_one_iff x).1 ?_⟩⟩
  · obtain ⟨a, s, t | t⟩ := IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq ⟨P, inferInstance, z⟩ x
    · exact ⟨a, s, s.2, t⟩
    · exact ⟨s, a, (e a).2 (le_antisymm (v a) (((e s).1 s.2).ge.trans (t ▸ (map_mul _ _ _).le.trans (mul_le_of_le_one_left' ((O.valuation_le_one_iff x).2 m))))), t⟩
  · have := v a
    rwa [← t, map_mul, (e s).1 p, mul_one] at this

theorem w550994 {B : Type} [CommRing B] [IsDedekindDomain B] {P Q : Ideal B} [P.IsPrime] {e : ℕ} {w h a b s : B} (f : Ideal.span {w} = P ^ e * Q) (m : h ∈ Q) (t : s ∉ P) (z : a * w = b * s) : w ∣ h * b := by
  have o : b * s ∈ P ^ e := (f.le.trans (Ideal.mul_le_inf.trans inf_le_left)) (Ideal.mem_span_singleton'.2 ⟨a, z⟩)
  rw [← Ideal.mem_span_singleton, f, mul_comm h]
  rw [mul_comm] at o
  exact Ideal.mul_mem_mul ((Ideal.IsPrime.mul_mem_pow P o).resolve_left t) m
section
variable [CharZero F] [FiniteDimensional F K] {R B : Type} [CommRing R] [IsDomain R] [ValuationRing R] [WfDvdMonoid R] [Algebra R F] [IsFractionRing R F] [Algebra R K] [IsScalarTower R F K]
  [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K] [IsIntegralClosure B R K] {w : R}
omit [ValuationRing R] [WfDvdMonoid R] in
theorem gen (n : w ≠ 0) (x : B) : ∃ y : B, F⟮algebraMap B K (x + algebraMap R B w * y)⟯ = ⊤ := by
  obtain ⟨γ, g⟩ := Field.exists_primitive_element F K
  have := Field.finite_intermediateField_of_exists_primitive_element F K ⟨γ, g⟩
  obtain ⟨c, c0, i⟩ := ((IsFractionRing.isAlgebraic_iff R F K).2 (Algebra.IsAlgebraic.isAlgebraic γ)).exists_integral_multiple
  obtain ⟨y, e⟩ := (IsIntegralClosure.isIntegral_iff (A := B)).1 i
  obtain ⟨i, j, w842588, s⟩ := Finite.exists_ne_map_eq_of_infinite fun m : ℕ => F⟮algebraMap B K (x + algebraMap R B w * (m * y))⟯
  have := sub_mem (mem_adjoin_simple_self F _) (s.ge (mem_adjoin_simple_self F _))
  refine ⟨i * y, top_le_iff.1 (g.ge.trans (adjoin_simple_le_iff.2 ?_))⟩
  generalize F⟮algebraMap B K (x + algebraMap R B w * (i * y))⟯ = L at this
  refine (L.toSubmodule.smul_mem_iff (mul_ne_zero (sub_ne_zero.2 ((Nat.cast_injective (R := F)).ne w842588))
    ((map_ne_zero_iff _ (IsFractionRing.injective R F)).2 (mul_ne_zero n c0)))).1 (Set.mem_of_eq_of_mem ?_ this)
  simp only [Algebra.smul_def, map_add, map_mul, map_sub, map_natCast, e, ← IsScalarTower.algebraMap_apply]
  ring
theorem w768951 (n : ¬ IsUnit w) {θ : B} (w504903 : F⟮algebraMap B K θ⟯ = ⊤) : (∃ r : ℕ, ∀ b, ∃ q : R[X], algebraMap R B w ^ r * b = aeval θ q) ∧
    ∀ q : R[X], aeval θ q = 0 ↔ minpoly R (algebraMap B K θ) ∣ q := by
  have j := IsIntegralClosure.algebraMap_injective B R K
  have i : ∀ b, IsIntegral R (algebraMap B K b) := fun b => IsIntegralClosure.isIntegral_iff.2 ⟨b, rfl⟩
  have : FaithfulSMul R K := .trans R F K
  refine ⟨?_, fun q => by rw [← minpoly.isIntegrallyClosed_dvd_iff (i θ), aeval_algebraMap_apply, map_eq_zero_iff _ j]⟩
  obtain ⟨pb, w605533⟩ : ∃ pb : PowerBasis F K, pb.gen = algebraMap B K θ := ⟨_, PowerBasis.ofAdjoinSimpleEqTop_gen (Algebra.IsIntegral.isIntegral _) w504903⟩
  obtain ⟨d, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.discr_isIntegral F (R := R) (b := pb.basis) fun l => by rw [pb.basis_eq_pow, w605533]; exact (i θ).pow _)
  obtain ⟨r, z⟩ := FiniteMultiplicity.of_not_isUnit (b := d) n fun z => Algebra.discr_not_zero_of_basis F pb.basis (by rw [← e, z, map_zero])
  obtain ⟨x, z⟩ := (ValuationRing.dvd_total _ _).resolve_left z
  refine ⟨r + 1, fun b => ?_⟩
  obtain ⟨q, s⟩ := (Algebra.adjoin_singleton_eq_range_aeval R pb.gen).le (Algebra.discr_mul_isIntegral_mem_adjoin F (w605533 ▸ i θ) (i (algebraMap R B x * b)))
  refine ⟨q, j ?_⟩
  rw [← aeval_algebraMap_apply, ← w605533, show aeval pb.gen q = _ from s, ← e, ← map_pow, z, map_mul (algebraMap R B), mul_assoc, map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]
end

theorem top [CharZero F] [FiniteDimensional F K] (O : ValuationSubring K) [IsDiscreteValuationRing O] (c : ∀ n : ℕ, n ≠ 0 → O.valuation n = 1) {u : F} (n : u ≠ 0)
    (l : O.valuation (algebraMap F K u) < 1) : (∃ h, IsIntegral (O.comap (algebraMap F K)) h ∧ O.valuation h = 1 ∧ ∀ O' : ValuationSubring K,
      (∀ a, algebraMap F K a ∈ O → algebraMap F K a ∈ O') → O'.valuation (algebraMap F K u) < 1 → O' = O ∨ O'.valuation h < 1) ∧
    ((∀ a, O.valuation a < 1 → O.valuation a ≤ O.valuation (algebraMap F K u)) → ∃ (θ : K) (χ : F[X]), F⟮θ⟯ = ⊤ ∧ χ.Monic ∧ aeval θ χ = 0 ∧
      (∀ n, algebraMap F K (χ.coeff n) ∈ O) ∧ O.valuation (aeval θ χ.derivative) = 1) := by
  have := v004607 (F := F) O
  obtain ⟨R, hR⟩ : ∃ R, R = O.comap (algebraMap F K) := ⟨_, rfl⟩
  have w566685 : ∀ a, a ∈ R ↔ algebraMap F K a ∈ O := fun a => hR ▸ Iff.rfl
  rw [← hR] at this ⊢
  have : IsPrincipalIdealRing R := ((IsBezout.TFAE (R := R)).out 4 2).1 this
  have := IsIntegralClosure.isDedekindDomain R F K (integralClosure R K)
  have := IsIntegralClosure.finite R F K (integralClosure R K)
  have := integralClosure.isFractionRing_of_finite_extension (A := R) F K
  have up : ∀ O' : ValuationSubring K, (∀ a, algebraMap F K a ∈ O → algebraMap F K a ∈ O') → ∀ b, algebraMap (integralClosure R K) K b ∈ O' := fun O' h b => by
    obtain ⟨y, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.map_of_comp_eq ((algebraMap R K).codRestrict O' fun a => h a ((w566685 a).1 a.2)) (RingHom.id K) rfl b.2)
    exact Set.mem_of_eq_of_mem (show (b : K) = y from e.symm) y.2
  let w : R := ⟨u, (w566685 u).2 ((O.valuation_le_one_iff _).1 l.le)⟩
  have u0 : algebraMap F K u ≠ 0 := (_root_.map_ne_zero _).2 n
  have w579066 : algebraMap R (integralClosure R K) w ≠ 0 := fun t => u0 (congrArg Subtype.val t)
  obtain ⟨P, p, p1, p2⟩ := w219048 O (up O fun _ h => h) w579066 l
  have w745381 : algebraMap R _ w ∈ P := by_contra fun t => l.ne ((p1 _).1 t)
  obtain ⟨e, Q, q, f⟩ := WfDvdMonoid.max_power_factor (mt Ideal.span_singleton_eq_bot.1 w579066) (Ideal.prime_of_isPrime (fun t => w579066 (t.le w745381)) p.isPrime).irreducible
  obtain ⟨h, h1, h2⟩ := SetLike.not_le_iff_exists.1 (mt Ideal.dvd_iff_le.2 q)
  refine ⟨⟨h, h.2, (p1 h).1 h2, fun O' a b => ?_⟩, fun un => ?_⟩
  · obtain ⟨P', p', w087246, w105579⟩ := w219048 O' (up O' a) w579066 b
    refine (p'.isPrime.mul_le.1 (f.ge.trans ((Ideal.span_singleton_le_iff_mem _).2 (by_contra fun t => b.ne ((w087246 _).1 t))))).imp (fun t => ?_) fun t =>
      ((O'.valuation_le_one_iff _).2 (up O' a h)).lt_of_ne fun z => (w087246 h).2 z (t h1)
    obtain rfl := p.eq_of_le p'.ne_top (Ideal.IsPrime.le_of_pow_le t)
    exact SetLike.ext fun x => (w105579 x).trans (p2 x).symm
  have hb : ∀ b ∈ P, algebraMap R _ w ∣ h * b := fun b m => by
    obtain ⟨a, s, t, z⟩ := (p2 (b / algebraMap F K u)).1 ((O.valuation_le_one_iff _).1 (by
      rw [map_div₀]
      exact div_le_one_of_le₀ (un _ (((O.valuation_le_one_iff _).2 (up O (fun _ h => h) b)).lt_of_ne fun z => (p1 b).2 z m)) zero_le))
    rw [div_mul_eq_mul_div, div_eq_iff u0] at z
    have := p.isPrime
    exact w550994 (a := a) f h1 t (Subtype.ext z.symm)
  obtain ⟨β, hβ⟩ := v418731 (R := R) P (fun m t => by_contra fun z => (p1 m).2 (c m z) t) h2
  obtain ⟨y, w504903⟩ := gen (F := F) (K := K) (w := w) (fun t => n (congrArg Subtype.val t)) (h * β)
  obtain ⟨t1, t2, G, w823203, w748634⟩ := hβ (h * β + algebraMap R _ w * y) (by rw [add_sub_cancel_left]; exact P.mul_mem_right _ w745381)
  have tb : ∀ b ∈ P, algebraMap R _ w ∣ (h * β + algebraMap R _ w * y) * b := fun b m => by
    rw [add_mul, mul_right_comm]
    exact ((hb b m).mul_right _).add ((dvd_mul_right _ _).mul_right _)
  generalize h * β + algebraMap R _ w * y = θ at w504903 t1 t2 w823203 w748634 tb
  obtain ⟨⟨r, c1⟩, c2⟩ := w768951 (w := w) (fun z => p.ne_top (P.eq_top_of_isUnit_mem w745381 (z.map _))) w504903
  refine ⟨_, (minpoly R (algebraMap _ K θ)).map (algebraMap R F), w504903, (minpoly.monic θ.2).map _, by rw [aeval_map_algebraMap, minpoly.aeval], fun m => by
    rw [coeff_map]; exact (w566685 _).1 (Subtype.prop _), ?_⟩
  rw [derivative_map, aeval_map_algebraMap, aeval_algebraMap_apply]
  exact (p1 _).1 (w453116 (p := p.isPrime) t1 w745381 tb t2 c1 c2 w823203 w748634)

theorem v121985 {k σ : Type} [Field k] [Algebra k K] (u : σ → K) (i : σ) {P : MvPolynomial σ k} (n : P ≠ 0) : ∃ m : ℕ, ∀ O : ValuationSubring K, (∀ c, algebraMap k K c ∈ O) → (∀ j, u j ∈ O) →
    O.valuation (u i) < 1 → (∀ Q : MvPolynomial σ k, Q ≠ 0 → i ∉ Q.vars → O.valuation (MvPolynomial.aeval u Q) = 1) → O.valuation (MvPolynomial.aeval u P) = O.valuation (u i) ^ m := by
  obtain ⟨m, Q, d, rfl⟩ := WfDvdMonoid.max_power_factor n (MvPolynomial.X_prime (i := i)).irreducible
  refine ⟨m, fun O c a l h => ?_⟩
  have e := h _ (mt MvPolynomial.X_dvd_iff_modMonomial_eq_zero.2 d) fun t => by
    obtain ⟨s, p, q⟩ := (MvPolynomial.mem_vars_iff_mem_support i).1 t
    exact MvPolynomial.mem_support_iff.1 p (MvPolynomial.coeff_modMonomial_of_le _ (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 q))))
  rw [map_mul, map_mul, map_pow, map_pow, MvPolynomial.aeval_X, ← Q.divMonomial_add_modMonomial_single i, map_add, Valuation.map_add_eq_of_lt_right, e, mul_one]
  rw [e, map_mul, map_mul, MvPolynomial.aeval_X]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (MvPolynomial.eval₂_mem (fun _ _ => c _) a))).trans_lt l
end w803620.w670903

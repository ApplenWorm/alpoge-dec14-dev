import Mathlib
set_option autoImplicit false

open Polynomial

namespace w803620.w707630
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem v791575 {O : ValuationSubring K} {u x : K} (hu : O.valuation u = 1) (h : u * x ∈ O) : x ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rwa [map_mul, hu, one_mul] at h

theorem w566179 {A : Type} [CommRing A] [Algebra A K] {O : ValuationSubring K} (h : ∀ x : A, algebraMap A K x ∈ O) {y : K}
    (hy : IsIntegral A y) : y ∈ O := by
  obtain ⟨p, m, e⟩ := hy
  have : IsIntegral O y := ⟨p.map ((algebraMap A K).codRestrict O h), m.map _, by rw [eval₂_map]; exact e⟩
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact z.2

theorem w348245 {B : Type} [CommRing B] [Algebra B K] {O : ValuationSubring K} (hO : ∀ b : B, algebraMap B K b ∈ O) {a : K} (ha : a ∈ O)
    (hB : ∀ c : B, IsIntegral B (c • a) → ∃ b : B, algebraMap B K b = c • a) (n : ℕ) : ∀ p : B[X], p.natDegree ≤ n → aeval a p = 0 →
      (∃ i, O.valuation (algebraMap B K (p.coeff i)) = 1) → ∃ s b : B, O.valuation (algebraMap B K s) = 1 ∧ algebraMap B K b = s • a := by
  induction n with
  | zero =>
    rintro p d e ⟨i, hi⟩
    rw [eq_C_of_natDegree_le_zero d, aeval_C] at e
    rw [eq_C_of_natDegree_le_zero d, coeff_C] at hi
    split_ifs at hi
    · rw [e, map_zero] at hi; exact absurd hi zero_ne_one
    · rw [map_zero, map_zero] at hi; exact absurd hi zero_ne_one
  | succ n ih =>
    rintro p d e ⟨i, hi⟩
    rcases d.lt_or_eq with d' | d'
    · exact ih p (by omega) e ⟨i, hi⟩
    have l := isIntegral_leadingCoeff_smul p a e
    rw [leadingCoeff, d'] at l
    obtain ⟨b, hb⟩ := hB _ l
    rcases ((O.valuation_le_one_iff _).2 (hO (p.coeff (n + 1)))).lt_or_eq with c | c
    · have vb : O.valuation (algebraMap B K b) < 1 := by
        rw [hb, Algebra.smul_def, map_mul]
        exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 ha)).trans_lt c
      refine ih (p - monomial (n + 1) (p.coeff (n + 1)) + monomial n b) (natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_) ?_ ⟨i, ?_⟩
      · rw [coeff_add, coeff_sub, coeff_monomial, coeff_monomial, if_neg hN.ne, add_zero]
        split_ifs with h
        · rw [h, sub_self]
        · rw [sub_zero]; exact coeff_eq_zero_of_natDegree_lt (by omega)
      · rw [map_add, map_sub, e, aeval_monomial, aeval_monomial, hb, Algebra.smul_def]; ring
      · have : n + 1 ≠ i := fun h => c.ne (h ▸ hi)
        rw [coeff_add, coeff_sub, coeff_monomial, coeff_monomial, if_neg this, sub_zero]
        split_ifs
        · rw [map_add, Valuation.map_add_eq_of_lt_left _ (hi ▸ vb), hi]
        · rw [add_zero, hi]
    · exact ⟨_, b, c, hb⟩

theorem ev {A : Type} [CommRing A] [Algebra A K] {O : ValuationSubring K} (h : ∀ x : A, algebraMap A K x ∈ O) {θ : K} (hθ : θ ∈ O)
    (δ : Derivation ℤ K K) (hδ : ∀ x : A, δ (algebraMap A K x) ∈ O) (g : A[X]) :
    aeval θ g ∈ O ∧ δ (aeval θ g) - aeval θ (derivative g) * δ θ ∈ O := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, add_mul, add_sub_add_comm]
    exact ⟨add_mem hp.1 hq.1, add_mem hp.2 hq.2⟩
  | monomial n c =>
    rw [derivative_monomial, aeval_monomial, aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow, map_mul, map_natCast]
    refine ⟨mul_mem (h c) (pow_mem hθ n), ?_⟩
    convert mul_mem (pow_mem hθ n) (hδ c) using 1
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring

theorem v418731 (O : ValuationSubring K) {a : K} (ha : IsAlgebraic k a) :
    ∃ p : (O.comap (algebraMap k K))[X], aeval a p = 0 ∧ ∃ i, p.coeff i = 1 := by
  obtain ⟨p, p0, e⟩ := ha
  obtain ⟨i, m768693, hi⟩ := Finset.exists_max_image p.support (fun i => O.valuation (algebraMap k K (p.coeff i))) (support_nonempty.2 p0)
  have c0 : p.coeff i ≠ 0 := mem_support_iff.1 m768693
  have v0 : 0 < O.valuation (algebraMap k K (p.coeff i)) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 c0))
  have : C (p.coeff i)⁻¹ * p ∈ lifts (algebraMap (O.comap (algebraMap k K)) k) := by
    refine (lifts_iff_coeff_lifts _).2 fun j => ⟨⟨(C (p.coeff i)⁻¹ * p).coeff j, ?_⟩, rfl⟩
    rw [ValuationSubring.mem_comap, ← O.valuation_le_one_iff, coeff_C_mul, map_mul, map_mul, map_inv₀, map_inv₀, inv_mul_le_one₀ v0]
    by_cases m : j ∈ p.support
    · exact hi j m
    · rw [notMem_support_iff.1 m, map_zero, map_zero]; exact zero_le
  obtain ⟨q, hq⟩ := (mem_lifts _).1 this
  refine ⟨q, by rw [← aeval_map_algebraMap k, hq, map_mul, e, mul_zero], i, Subtype.ext ?_⟩
  have := congrArg (coeff · i) hq
  simp only [coeff_map, coeff_C_mul, inv_mul_cancel₀ c0] at this
  exact this

theorem v044035 (O : ValuationSubring K) (θ : K) (χ : k[X]) (δ : Derivation ℤ K K) (m : χ.Monic) (e : aeval θ χ = 0)
    (c : ∀ n, algebraMap k K (χ.coeff n) ∈ O) (d : O.valuation (aeval θ (derivative χ)) = 1)
    (hδ : ∀ a ∈ Set.range (algebraMap k K), a ∈ O → δ a ∈ O) (a : K) (w845128 : a ∈ IntermediateField.adjoin k {θ}) (ha : a ∈ O) : δ a ∈ O := by
  obtain ⟨p, w855738, i, pi⟩ := v418731 (k := k) O (a := a) (by
    have := IntermediateField.adjoin.finiteDimensional (K := k) (x := θ) ⟨χ, m, e⟩
    exact IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (R := k) (⟨a, w845128⟩ : IntermediateField.adjoin k {θ})))
  have hc : ∀ x : k, algebraMap k K x ∈ O ↔ x ∈ O.comap (algebraMap k K) := fun _ => Iff.rfl
  generalize O.comap (algebraMap k K) = A at p w855738 pi hc
  have hA : ∀ x : A, algebraMap A K x ∈ O := fun x => (hc x).2 x.2
  have hd : ∀ x : A, δ (algebraMap A K x) ∈ O := fun x => hδ _ ⟨x, rfl⟩ (hA x)
  have w919495 : IsIntegral k θ := ⟨χ, m, e⟩
  obtain ⟨χ₀, rfl, -, m₀⟩ := lifts_and_degree_eq_and_monic (f := algebraMap A k)
    ((lifts_iff_coeff_lifts _).2 fun j => ⟨⟨_, (hc _).1 (c j)⟩, rfl⟩) m
  have lift : ∀ g : k[X], (∀ i, IsIntegral A (g.coeff i)) → ∃ g₀ : A[X], g₀.map (algebraMap A k) = g := fun g hg =>
    (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun j => IsIntegrallyClosed.isIntegral_iff.1 (hg j))
  obtain ⟨q, hq⟩ := minpoly.dvd k θ e
  have w246276 : q.Monic := (minpoly.monic w919495).of_mul_monic_left (hq ▸ m)
  have w916811 := isIntegral_coeff_of_dvd χ₀ _ m₀ (minpoly.monic w919495) ⟨q, hq⟩
  obtain ⟨μ₀, hμ⟩ := lift _ w916811
  obtain ⟨q₀, rfl⟩ := lift _ (isIntegral_coeff_of_dvd χ₀ q m₀ w246276 ⟨_, hq.trans (mul_comm _ _)⟩)
  have hθ : θ ∈ O := w566179 hA ⟨χ₀, m₀, by rwa [aeval_map_algebraMap] at e⟩
  have E := ev hA hθ δ hd
  have w950310 : δ θ ∈ O := by
    have := (E χ₀).2
    rw [aeval_map_algebraMap] at e
    rw [derivative_map, aeval_map_algebraMap] at d
    rw [e, map_zero, zero_sub, neg_mem_iff] at this
    exact v791575 d this
  have E' : ∀ g : A[X], δ (aeval θ g) ∈ O := fun g => by
    have := add_mem (E g).2 (mul_mem (E (derivative g)).1 w950310)
    rwa [sub_add_cancel] at this
  have w505840 : O.valuation (aeval θ (derivative (minpoly k θ))) = 1 := by
    rw [hq, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero, map_mul, aeval_map_algebraMap] at d
    refine le_antisymm ?_ (d.ge.trans (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (E q₀).1)))
    rw [← hμ, derivative_map, aeval_map_algebraMap]
    exact (O.valuation_le_one_iff _).2 (E _).1
  let ψ : k[X] →ₐ[A] K := (aeval θ : k[X] →ₐ[k] K).restrictScalars A
  have w262425 : a ∈ ψ.range := by
    have : a ∈ (IntermediateField.adjoin k {θ}).toSubalgebra := w845128
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic w919495.isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at this
    exact this
  let B : Subalgebra A K := integralClosure A K ⊓ ψ.range
  have : Algebra.IsIntegral A B := ⟨fun x => (isIntegral_algHom_iff B.val Subtype.val_injective).1 x.2.1⟩
  have G : ∀ y : B, δ (aeval θ (derivative (minpoly k θ)) * y) ∈ O := fun y => by
    obtain ⟨g, hg, w583643⟩ := exists_derivative_mul_eq_and_isIntegral_coeff (φ := ψ.rangeRestrict) ψ.rangeRestrict_surjective
      (minpoly.monic w919495) w916811 (Ideal.ext fun f => by
        rw [RingHom.mem_ker, Ideal.mem_span_singleton, minpoly.dvd_iff]
        exact Subtype.ext_iff) (y := ⟨y, y.2.2⟩) ((isIntegral_algHom_iff ψ.range.val Subtype.val_injective).1 y.2.1)
    obtain ⟨g₀, rfl⟩ := lift g w583643
    have h : aeval θ (derivative (minpoly k θ)) * y = aeval θ (g₀.map (algebraMap A k)) := congrArg Subtype.val hg
    rw [h, aeval_map_algebraMap]
    exact E' g₀
  obtain ⟨s, b, w356495, hb⟩ := w348245 (B := B) (O := O) (fun b => w566179 hA b.2.1) ha
    (fun c hc => ⟨⟨c * a, isIntegral_trans (A := B) _ hc, mul_mem c.2.2 w262425⟩, rfl⟩) _ (p.map (algebraMap A B)) le_rfl
    (by rw [aeval_map_algebraMap, w855738]) ⟨i, by rw [coeff_map, pi, map_one, map_one, map_one]⟩
  have hb' : (b : K) = s * a := hb
  have vs' : O.valuation (s : K) = 1 := w356495
  have h := sub_mem (G b) (mul_mem ha (G s))
  rw [hb', ← mul_assoc, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_right] at h
  exact v791575 (by rw [map_mul, w505840, vs', one_mul]) h

end w803620.w707630

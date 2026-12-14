import P.M58392

noncomputable section

namespace w439130.w285463

open w705092

namespace w678432
open Polynomial IntermediateField Module
open scoped LaurentSeries

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w053564 (u : K) : k⟮u⁻¹⟯ = k⟮u⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]; exact inv_mem (mem_adjoin_simple_self k u)
  · rw [adjoin_simple_le_iff]; simpa using inv_mem (mem_adjoin_simple_self k u⁻¹)

theorem w713358 (Q : ValuationSubring K) (hQ : ∀ a : k, algebraMap k K a ∈ Q) {v : K}
    (w573381 : v ∈ Q) (p : k[X]) : aeval v p ∈ Q := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact mul_mem (hQ c) (pow_mem w573381 n)

theorem w154774 (Q : ValuationSubring K) (hQ : ∀ a : k, algebraMap k K a ∈ Q) {c : k}
    (hc : c ≠ 0) : Q.valuation (algebraMap k K c) = 1 := by
  have h1 := (Q.valuation_le_one_iff _).2 (hQ c⁻¹)
  have h0 : Q.valuation (algebraMap k K c) ≠ 0 := by simp [hc]
  rw [map_inv₀, map_inv₀] at h1
  exact le_antisymm ((Q.valuation_le_one_iff _).2 (hQ c)) ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h1)

theorem w921950 (Q : ValuationSubring K) (hQ : ∀ a : k, algebraMap k K a ∈ Q) {v : K}
    (w573381 : Q.valuation v < 1) (q : k[X]) (hq : q.coeff 0 ≠ 0) : Q.valuation (aeval v q) = 1 := by
  have w734758 : v ∈ Q := (Q.valuation_le_one_iff _).1 w573381.le
  conv_lhs => rw [← divX_mul_X_add q]
  rw [map_add, map_mul, aeval_X, aeval_C, Valuation.map_add_eq_of_lt_right, w154774 Q hQ hq]
  rw [w154774 Q hQ hq, map_mul]
  calc _ ≤ 1 * Q.valuation v := by
        rw [one_mul]
        exact mul_le_of_le_one_left' ((Q.valuation_le_one_iff _).2 (w713358 Q hQ w734758 _))
    _ < 1 := by rw [one_mul]; exact w573381

theorem v674953 (Q : ValuationSubring K) (hQ : ∀ a : k, algebraMap k K a ∈ Q) {v : K}
    (w961853 : v ≠ 0) (w573381 : Q.valuation v < 1) (a b : ℕ) (r s : k[X]) (hr : r.coeff 0 ≠ 0)
    (hs : s.coeff 0 ≠ 0) : v ^ a * aeval v r / (v ^ b * aeval v s) ∈ Q ↔ b ≤ a := by
  rw [← Q.valuation_le_one_iff, map_div₀, map_mul, map_mul, map_pow, map_pow,
    w921950 Q hQ w573381 r hr, w921950 Q hQ w573381 s hs, mul_one, mul_one]
  have h0 : 0 < Q.valuation v := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 w961853)
  rw [div_le_one₀ (pow_pos h0 _), pow_le_pow_iff_right_of_lt_one₀ h0 w573381]

theorem w335421 (p : k[X]) (hp : p ≠ 0) :
    ∃ (a : ℕ) (q : k[X]), p = (Polynomial.X : k[X]) ^ a * q ∧ q.coeff 0 ≠ 0 := by
  obtain ⟨q, h, hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  exact ⟨_, q, by simpa using h, fun h0 => hn (by simpa using X_dvd_iff.2 h0)⟩

theorem v683352 {v : K} (hK : k⟮v⟯ = ⊤) (Q P : ValuationSubring K)
    (hQ : ∀ a : k, algebraMap k K a ∈ Q) (hP : ∀ a : k, algebraMap k K a ∈ P) (w961853 : v ≠ 0)
    (w734758 : Q.valuation v < 1) (w940719 : P.valuation v < 1) (y : K) (hy : y ∈ Q) : y ∈ P := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k y).1 (by rw [hK]; exact mem_top)
  by_cases hr : r = 0
  · simp [hr]
  by_cases hs : s = 0
  · simp [hs]
  obtain ⟨a, r', rfl, hr'⟩ := w335421 r hr
  obtain ⟨b, s', rfl, hs'⟩ := w335421 s hs
  simp only [map_mul, map_pow, aeval_X] at hy ⊢
  exact (v674953 P hP w961853 w940719 a b r' s' hr' hs').2 ((v674953 Q hQ w961853 w734758 a b r' s' hr' hs').1 hy)


theorem w295066 (Q : ValuationSubring K) {u : K} (hu : u ∉ Q) : Q.valuation u⁻¹ < 1 := by
  have h1 : u⁻¹ ∈ Q := (Q.mem_or_inv_mem u).resolve_left hu
  refine lt_of_le_of_ne ((Q.valuation_le_one_iff _).2 h1) fun h => hu ?_
  rw [← Q.valuation_le_one_iff, ← inv_inv u, map_inv₀, h, inv_one]

theorem w773700 (j : K →ₐ[k] k⸨X⸩) (c : k) : (j (algebraMap k K c)).order = 0 := by
  rw [j.commutes, LaurentSeries.algebraMap_apply]; exact HahnSeries.order_C

theorem w857460 (j : K →ₐ[k] k⸨X⸩) {y : K} (hy : y ≠ 0) : (j y⁻¹).order = -(j y).order := by
  have h1 : j y ≠ 0 := (map_ne_zero j).2 hy
  have h2 : j y⁻¹ ≠ 0 := (map_ne_zero j).2 (inv_ne_zero hy)
  have := HahnSeries.order_mul h1 h2
  rw [← map_mul, mul_inv_cancel₀ hy, map_one, HahnSeries.order_one] at this
  omega

theorem w410280 (w572634 : w847161) (j : K →ₐ[k] k⸨X⸩) {u : K} (hu : k⟮u⟯ = ⊤)
    (ho : (j u).order < 0) : w705092.Field.w096939 j u := by
  obtain ⟨w071842, -, w855329⟩ := (w572634 k K).2 j
  have w519874 : ∀ a : k, algebraMap k K a ∈ w071842 := fun a => (w855329 _).1 (by rw [w773700])
  have hu0 : u ≠ 0 := by rintro rfl; simp at ho
  have w456127 : u ∉ w071842 := fun h => absurd ((w855329 u).2 h) (not_le.2 ho)
  rintro P hP ⟨y, w883883, hy⟩
  by_contra hu'
  have := v683352 (by rw [w053564]; exact hu) P w071842 hP w519874 (inv_ne_zero hu0)
    (w295066 P hu') (w295066 w071842 w456127) y w883883
  exact absurd ((w855329 y).2 this) (not_le.2 hy)

theorem v247440 {u : K} (ht : Transcendental k u) (hu : k⟮u⟯ = ⊤) :
    v911682 k u = Algebra.adjoin k {u} := by
  let R := Algebra.adjoin k {u}
  let e : k[X] ≃ₐ[k] R := (AlgEquiv.ofInjective (aeval u) (transcendental_iff_injective.1 ht)).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval k u).symm)
  have : IsIntegrallyClosed R := IsIntegrallyClosed.of_equiv e.toRingEquiv
  have : IsFractionRing R K := IsFractionRing.of_field R K fun z => by
    obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff k z).1 (by rw [hu]; exact mem_top)
    exact ⟨⟨_, aeval_mem_adjoin_singleton k u⟩, ⟨_, aeval_mem_adjoin_singleton k u⟩, h⟩
  have hb := IsIntegrallyClosed.integralClosure_eq_bot R K
  ext x
  change x ∈ integralClosure R K ↔ x ∈ R
  rw [hb, Algebra.mem_bot]
  constructor
  · rintro ⟨y, rfl⟩; exact y.2
  · intro hx; exact ⟨⟨x, hx⟩, rfl⟩

theorem w129262 {u : K} (ht : Transcendental k u) : Transcendental k u⁻¹ :=
  fun h => ht (IsAlgebraic.inv_iff.1 h)

theorem w503507 {u : K} (hu0 : u ≠ 0) (n : ℕ) (p : k[X]) :
    u⁻¹ ^ n * aeval u p ∈
      (Algebra.adjoin k {u}).toSubmodule ⊔ (Algebra.adjoin k {u⁻¹}).toSubmodule := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add]; exact add_mem hp hq
  | monomial i c =>
    rw [aeval_monomial]
    rcases le_total n i with h | h
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      apply Submodule.mem_sup_left
      have : u⁻¹ ^ n * (algebraMap k K c * u ^ (n + m)) = algebraMap k K c * u ^ m := by
        rw [pow_add, inv_pow]; field_simp
      rw [this]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c)
        (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton k u) m)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      apply Submodule.mem_sup_right
      have : u⁻¹ ^ (i + m) * (algebraMap k K c * u ^ i) = algebraMap k K c * u⁻¹ ^ m := by
        rw [pow_add, inv_pow, inv_pow]; field_simp
      rw [this]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c)
        (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton k u⁻¹) m)

theorem w004127 {u : K} (ht : Transcendental k u) (hu : k⟮u⟯ = ⊤) :
    w199692 k K := by
  refine ⟨⟨u, ht, Module.finite_of_finrank_pos (by rw [finrank_eq_one_iff_eq_top.2 hu]; omega)⟩,
    fun x hx => ?_⟩
  have hi : IsIntegral (Algebra.adjoin k {u}) x := hx.isIntegral.tower_top
  have hx' : x ∈ Algebra.adjoin k {u} := by
    rw [← v247440 ht hu]; exact hi
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨p, rfl⟩ := hx'
  by_cases hp : p.natDegree = 0
  · exact ⟨p.coeff 0, by rw [eq_C_of_natDegree_eq_zero hp]; simp⟩
  · have hp0 : p ≠ 0 := fun h => hp (by simp [h])
    exact absurd (IsAlgebraic.of_aeval p hp
      (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.2 hp0)) hx) ht

theorem w596482 [PerfectField k] (hB : w625153) {u : K} (ht : Transcendental k u) (hu : k⟮u⟯ = ⊤) :
    w705092.w782387 k K 0 := by
  have hF := w004127 ht hu
  have hu0 : u ≠ 0 := by rintro rfl; exact ht isAlgebraic_zero
  have w146159 := hB.w238180 k K hF.1 u ht
  obtain ⟨-, hH⟩ := (hB.w290286 k K).2 hF
  obtain ⟨-, hr⟩ := hH _ _ w146159.1
  refine ((hB.w290286 k K).1 0).2 ⟨hF, ?_⟩
  rw [← hr]
  have : Subsingleton (H (v911682 k u) (v911682 k u⁻¹)) := by
    apply Submodule.Quotient.subsingleton_iff.2
    apply Submodule.comap_subtype_eq_top.2
    intro x hx
    obtain ⟨n, hn⟩ := (w146159.2.2.1 x).1 hx
    rw [v247440 ht hu, Algebra.adjoin_singleton_eq_range_aeval] at hn
    obtain ⟨p, hp⟩ := hn
    have hx' : x = u⁻¹ ^ n * aeval u p := by
      have hp' : aeval u p = u ^ n * x := hp
      rw [hp', ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hu0, one_pow, one_mul]
    rw [hx', v247440 ht hu, v247440 (w129262 ht) (by rw [w053564]; exact hu)]
    exact w503507 hu0 n p
  exact Module.finrank_zero_of_subsingleton

theorem v074849 [PerfectField k] (hB : w625153) (w886503 : w912831) (j : K →ₐ[k] k⸨X⸩)
    (hg : w705092.w782387 k K 0) (ht : ∃ t, (j t).order = 1) :
    ∃ u : K, k⟮u⟯ = ⊤ ∧ (j u).order < 0 := by
  have w328243 := Set.encard_eq_zero.1 (hB.w658876 k K 0 j hg ht).1.2
  have h1 : (1 : ℕ) ∉ {m : ℕ | ∀ f ∈ w801563 j, f.order ≠ -(m : ℤ)} := by
    rw [w328243]; simp
  simp only [Set.mem_ofPred_eq, not_forall, not_not] at h1
  obtain ⟨f, hf, hfo⟩ := h1
  obtain ⟨y, hy, rfl⟩ := ((hB.w160900 k K 0 j hg ht).1 f).1 hf
  have hyo : (j y).order = -((1 : ℕ) : ℤ) := by simpa using hfo
  obtain ⟨-, hd, -⟩ := w886503 k K 0 j hg ht y 1 hy hyo one_pos
  exact ⟨y, finrank_eq_one_iff_eq_top.1 hd, by rw [hyo]; norm_num⟩

end w678432

theorem w678432 : w200145 := by
  intro hB w886503 k K _ _ _ _
  refine ⟨fun u ht hu => ⟨w678432.w596482 hB ht hu, w678432.v247440 ht hu⟩, ?_⟩
  intro j hg ht
  refine ⟨w678432.v074849 hB w886503 j hg ht, fun u hu ho => ?_⟩
  have hoff := w678432.w410280 hB.w142637 j hu ho
  refine ⟨hoff, ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (j u).order = -(n : ℤ) := ⟨(-(j u).order).toNat, by omega⟩
  obtain ⟨-, hd, -⟩ := w886503 k K 0 j hg ht u n hoff hn (by omega)
  rw [IntermediateField.finrank_eq_one_iff_eq_top.2 hu] at hd
  omega

end w439130.w285463
